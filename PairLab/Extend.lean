module

public import PairLab.Spectrum
public import PairLab.Eight
public import PairLab.ShortRelations
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
Character extension and the translation criterion. Orthogonality on the
subgroup and on the ambient finite group proves surjectivity of restriction.
The phase assignments need not be defined outside the supplied frequencies.
-/

namespace PairLab.Extend
open Spectrum Slice
open scoped Classical
noncomputable section

variable {G ι : Type} [AddCommGroup G] [Fintype G]

/-- Extend any complex character of a subgroup of a finite abelian group.
If there were no extension, every inner sum would vanish, whereas summing
first over the ambient dual gives exactly the order of G. -/
theorem extend (H : AddSubgroup G) (f : Dual H) :
    ∃ χ : Dual G, ∀ x : H, f x = χ x.val := by
  by_contra hn
  have nz (χ : Dual G) : χ.compAddMonoidHom H.subtype - f ≠ 0 := by
    intro h
    exact hn ⟨χ, fun x => DFunLike.congr_fun (sub_eq_zero.mp h).symm x⟩
  have zero : (∑ χ : Dual G, ∑ x : H, χ x.val * f (-x)) = 0 :=
    Finset.sum_eq_zero fun χ _ => AddChar.sum_eq_zero_iff_ne_zero.mpr (nz χ)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (0 : H) (Finset.mem_univ _)] at zero
  · simp at zero
  · intro x _ hx
    have hnz : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    rw [← Finset.sum_mul, AddChar.sum_apply_eq_zero_iff_ne_zero.mpr hnz, zero_mul]

/-- Descend a phase homomorphism through a generating map, then extend
the resulting character from its range. -/
theorem descend {A : Type} [AddCommGroup A] (u : A →+ G) (z : A →+ Phase)
    (h : ∀ a, u a = 0 → z a = 0) :
    ∃ χ : Dual G, ∀ a, val (z a) = χ (u a) := by
  have agree (a b : A) (e : u a = u b) : z a = z b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub, e, sub_self])
  choose rep hr using fun x : u.range => (show ∃ a, u a = x.val from x.property)
  let f : Dual u.range := {
    toFun := fun x => val (z (rep x))
    map_zero_eq_one' := by
      rw [h _ (hr 0), val_zero]
    map_add_eq_mul' := by
      intro x y
      have e : u (rep (x+y)) = u (rep x + rep y) := by
        rw [hr, map_add, hr, hr]; rfl
      rw [agree _ _ e, map_add, val_add] }
  obtain ⟨χ, hχ⟩ := extend u.range f
  refine ⟨χ, fun a => ?_⟩
  let x : u.range := ⟨u a, a, rfl⟩
  exact (congrArg val (agree (rep x) a (hr x)).symm).trans (hχ x)

variable [Fintype ι]

def combine {A : Type} [AddCommGroup A] (u : ι → A) : (ι → ℤ) →+ A where
  toFun c := ∑ i, c i • u i
  map_zero' := by simp
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem combine_single {A : Type} [AddCommGroup A] (u : ι → A) (i : ι) :
    combine u (Pi.single i 1) = u i := by
  change (∑ j, (Pi.single i 1 : ι → ℤ) j • u j) = u i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]

/-- Every relation-preserving phase assignment is evaluation at a single
group element, even for a redundant or incomplete frequency list. -/
theorem lift (u : ι → Dual G) (z : ι → Phase)
    (h : ∀ c : ι → ℤ, (∑ i, c i • u i) = 0 → (∑ i, c i • z i) = 0) :
    ∃ t : G, ∀ i, val (z i) = u i t := by
  obtain ⟨χ, hχ⟩ := descend (combine u) (combine z) h
  obtain ⟨t, rfl⟩ := AddChar.doubleDualEquiv.surjective χ
  refine ⟨t, fun i => ?_⟩
  have e := hχ (Pi.single i 1)
  rw [combine_single, combine_single] at e
  exact e

/-! ## Torsion counts and short relations -/

/-- Double counting the sum of χ(p x) transfers the p-torsion bound to
the dual without a noncanonical isomorphism or a choice of generators. -/
theorem dual_torsion_eq (G : Type) [AddCommGroup G] [Fintype G] (p : ℕ) :
    (Finset.univ.filter fun χ : Dual G => p • χ = 0).card =
    (Finset.univ.filter fun x : G => p • x = 0).card := by
  have eq :
      ((Finset.univ.filter fun χ : Dual G => p • χ = 0).card : ℂ) * Fintype.card G =
      ((Finset.univ.filter fun x : G => p • x = 0).card : ℂ) * Fintype.card G := by
    calc
      _ = ∑ χ : Dual G, ∑ x : G, χ (p • x) := by
        rw [Finset.natCast_card_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro χ _
        simpa only [AddChar.nsmul_apply, AddChar.map_nsmul_eq_pow, ite_mul,
          one_mul, zero_mul] using (AddChar.sum_eq_ite (p • χ)).symm
      _ = _ := by
        rw [Finset.sum_comm, Finset.natCast_card_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [AddChar.sum_apply_eq_ite, ite_mul, one_mul, zero_mul]
  exact Nat.cast_injective (mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) eq)

omit [Fintype G] in
theorem generators_separate (u : ι → G)
    (span : ∀ x, ∃ c : ι → ℤ, (∑ i, c i • u i) = x)
    {χ ψ : Dual G} (eq : ∀ i, χ (u i) = ψ (u i)) : χ = ψ := by
  apply DFunLike.ext
  intro x
  obtain ⟨c, rfl⟩ := span x
  have h (S : Finset ι) : χ (∑ i ∈ S, c i • u i) = ψ (∑ i ∈ S, c i • u i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, eq i, ih]
  exact h Finset.univ

/-- A p-torsion character is determined by the p-th roots of unity
assigned to a generating list. The list need not be independent. -/
theorem torsion_bound (u : ι → G)
    (span : ∀ x, ∃ c : ι → ℤ, (∑ i, c i • u i) = x) {p : ℕ} (hp : 0 < p) :
    (Finset.univ.filter fun χ : Dual G => p • χ = 0).card ≤ p ^ Fintype.card ι := by
  let R := (Polynomial.nthRoots p (1 : ℂ)).toFinset
  have size : R.card ≤ p :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p 1)
  let T := Finset.univ.filter fun χ : Dual G => p • χ = 0
  have mem (χ : T) (i : ι) : χ.val (u i) ∈ R := by
    unfold R
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hp]
    have hχ : p • χ.val = 0 := (Finset.mem_filter.mp χ.property).2
    exact DFunLike.congr_fun hχ (u i)
  let key : T → ι → R := fun χ i => ⟨χ.val (u i), mem χ i⟩
  have inj : Function.Injective key := by
    intro χ ψ h
    exact Subtype.ext (generators_separate u span fun i => congrArg Subtype.val (congrFun h i))
  have le := Fintype.card_le_of_injective key inj
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at le
  exact le.trans (Nat.pow_le_pow_left size _)

theorem dual_rank_three (u : Fin 3 → G)
    (span : ∀ x, ∃ c : Fin 3 → ℤ, (∑ i, c i • u i) = x) (p : ℕ) (hp : p.Prime) :
    (Finset.univ.filter fun χ : Dual G => p • χ = 0).card ≤ p ^ 3 := by
  simpa only [Fintype.card_fin] using torsion_bound u span hp.pos

theorem dual_cube (n : ℕ) [NeZero n] (p : ℕ) (hp : p.Prime) :
    (Finset.univ.filter fun χ : Dual (Fin 3 → ZMod n) => p • χ = 0).card ≤ p ^ 3 := by
  let u (i : Fin 3) : Fin 3 → ZMod n := Pi.single i 1
  refine dual_rank_three u ?_ p hp
  intro x
  refine ⟨fun i => ((x i).val : ℤ), ?_⟩
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [u, Pi.smul_apply, zsmul_eq_mul]
  · intro i _ h
    simp [u, Pi.single_eq_of_ne (Ne.symm h)]

/-- In particular the bound passes to the dual of a subgroup. Restricting
a character is not assumed to give a lift of the same order. -/
theorem dual_torsion_mono {A : Type} [AddCommGroup A] [Fintype A]
    (e : G →+ A) (he : Function.Injective e) (p : ℕ) :
    (Finset.univ.filter fun χ : Dual G => p • χ = 0).card ≤
      (Finset.univ.filter fun ψ : Dual A => p • ψ = 0).card := by
  rw [dual_torsion_eq, dual_torsion_eq]
  apply Finset.card_le_card_of_injOn e _ he.injOn
  intro x hx
  have h : p • x = 0 := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_nsmul, h, map_zero]⟩

theorem dual_subcube (n : ℕ) [NeZero n] (e : G →+ (Fin 3 → ZMod n))
    (he : Function.Injective e) (p : ℕ) (hp : p.Prime) :
    (Finset.univ.filter fun χ : Dual G => p • χ = 0).card ≤ p ^ 3 :=
  (dual_torsion_mono e he p).trans (dual_cube n p hp)

theorem four_suffices
    (rank : ∀ p : ℕ, p.Prime →
      (Finset.univ.filter fun χ : Dual G => p • χ = 0).card ≤ p ^ 3) :
    FourSuffices (Dual G) := by
  intro m u z test hz
  simpa only [one_zsmul] using
    Short.reduce rank u z test Finset.univ (fun _ => 1) (by simpa only [one_zsmul] using hz)

theorem lift_short
    (rank : ∀ p : ℕ, p.Prime →
      (Finset.univ.filter fun χ : Dual G => p • χ = 0).card ≤ p ^ 3)
    (u : ι → Dual G) (z : ι → Phase)
    (test : ∀ (S : Finset ι) (c : ι → ℤ), S.card ≤ 4 →
      (∑ i ∈ S, c i • u i) = 0 → (∑ i ∈ S, c i • z i) = 0) :
    ∃ t : G, ∀ i, val (z i) = u i t :=
  lift u z (Short.reduce rank u z test Finset.univ)

end
end PairLab.Extend
