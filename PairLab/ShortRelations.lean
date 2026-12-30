module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Integer relations in finite abelian groups of prime rank at most three.
For a fixed prime every quadruple has some relation with a coefficient
prime to that prime. This coefficient need not be a unit in the integers
or modulo the exponent of the entire group.
-/

namespace PairLab.Short
open scoped Classical
noncomputable section

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]

def combination (u : ι → A) (S : Finset ι) (c : ι → ℤ) : A :=
  ∑ i ∈ S, c i • u i

theorem combination_sub (u : ι → A) (S : Finset ι) (c d : ι → ℤ) :
    combination u S (fun i => c i - d i) = combination u S c - combination u S d := by
  simp only [combination, sub_smul, Finset.sum_sub_distrib]

theorem combination_step (u : ι → A) (S : Finset ι) (c d : ι → ℤ) (p : ℕ) :
    combination u S (fun i => c i + (p : ℤ) * d i) =
      combination u S c + p • combination u S d := by
  simp only [combination, add_smul, mul_smul, natCast_zsmul, Finset.sum_add_distrib,
    Finset.smul_sum]

/-! Record a point by its p-fold multiple and the difference from one
chosen lift. The difference belongs to the ambient p-torsion. -/

variable [Fintype A]

theorem image_bound (H : Finset A) (p : ℕ) :
    H.card ≤ (Finset.univ.filter fun x : A => p • x = 0).card *
      (H.image fun x => p • x).card := by
  let f : A → A := fun x => p • x
  let key : A → A × A := fun x => (x - Function.invFun f (f x), f x)
  have injective : Function.Injective key := by
    intro x y h
    have e : f x = f y := congrArg Prod.snd h
    have d : x - Function.invFun f (f x) = y - Function.invFun f (f y) := congrArg Prod.fst h
    rw [e] at d
    exact sub_left_inj.mp d
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn key _ injective.injOn
  intro x hx
  refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_image_of_mem f hx⟩
  have e : p • Function.invFun f (f x) = p • x := Function.invFun_eq (f := f) ⟨x, rfl⟩
  change p • (x - Function.invFun f (f x)) = 0
  rw [smul_sub, e, sub_self]

private def digit (T : Finset ι) {p : ℕ} (a : T → Fin p) (i : ι) : ℤ :=
  if hi : i ∈ T then ((a ⟨i, hi⟩).val : ℤ) else 0

private theorem same_digit {p : ℕ} {a b : Fin p} {x y : ℤ}
    (h : (p : ℤ) ∣ (a.val + (p : ℤ) * x) - (b.val + (p : ℤ) * y)) : a = b := by
  have sub : (p : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) := by
    convert h.sub (dvd_mul_right (p : ℤ) (x - y)) using 1
    ring
  have eq : (b.val : ℤ) % (p : ℤ) = (a.val : ℤ) % (p : ℤ) := Int.modEq_iff_dvd.mpr sub
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at eq
  omega

/-- If all relations on T vanish coefficientwise modulo p, the independent
digit vectors, translated by the multiples pH, all fit disjointly into H. -/
theorem independent_bound (u : ι → A) (T : Finset ι) (p : ℕ)
    (all : ∀ r : ι → ℤ, combination u T r = 0 → ∀ i ∈ T, (p : ℤ) ∣ r i) :
    p ^ T.card ≤ (Finset.univ.filter fun x : A => p • x = 0).card := by
  let H := Finset.univ.filter fun x : A => ∃ c : ι → ℤ, combination u T c = x
  let P := H.image fun x => p • x
  have pre (x : A) (hx : x ∈ P) : ∃ d : ι → ℤ, p • combination u T d = x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨d, by rw [hd]⟩
  let f : (T → Fin p) × A → A := fun z => combination u T (digit T z.1) + z.2
  have bound : ((Finset.univ : Finset (T → Fin p)) ×ˢ P).card ≤ H.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨a, x⟩ hx
      obtain ⟨d, hd⟩ := pre x (Finset.mem_product.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i => digit T a i + (p : ℤ) * d i, ?_⟩⟩
      change _ = combination u T (digit T a) + x
      rw [combination_step, hd]
    · rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
      obtain ⟨c, hc⟩ := pre x (Finset.mem_product.mp hx).2
      obtain ⟨d, hd⟩ := pre y (Finset.mem_product.mp hy).2
      change combination u T (digit T a) + x = combination u T (digit T b) + y at e
      let r := fun i => (digit T a i + (p : ℤ) * c i) - (digit T b i + (p : ℤ) * d i)
      have hr : combination u T r = 0 := by
        unfold r
        rw [combination_sub, combination_step, combination_step, hc, hd, e, sub_self]
      have ab : a = b := by
        funext i
        apply same_digit (x := c i.val) (y := d i.val)
        simpa only [r, digit, dite_eq_left i.property] using all r hr i.val i.property
      subst b
      exact Prod.ext rfl (add_left_cancel e)
  have nonempty : P.Nonempty := by
    have hmem : combination u T 0 ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hmem⟩
  have le := bound.trans (image_bound H p)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at le
  exact Nat.le_of_mul_le_mul_right le (Finset.card_pos.mpr nonempty)

theorem quadruple (u : ι → A) (T : Finset ι) (size : T.card = 4) {p : ℕ}
    (hp : p.Prime) (rank : (Finset.univ.filter (fun x : A => p • x = 0)).card ≤ p^3) :
    ∃ r : ι → ℤ, combination u T r = 0 ∧ ∃ i ∈ T, ¬ (p : ℤ) ∣ r i := by
  by_contra! all
  have bad := (independent_bound u T p all).trans rank
  rw [size] at bad
  exact (Nat.pow_lt_pow_right hp.one_lt (by decide : 3 < 4)).not_ge bad

/-! Subtract a multiple of a short relation from a multiple of the
original one, eliminating a chosen coordinate without dividing in B. -/

def eliminate (T : Finset ι) (c r : ι → ℤ) (j i : ι) : ℤ :=
  r j * c i - c j * (if i ∈ T then r i else 0)

omit [Fintype A] in
theorem combination_eliminate {T S : Finset ι} (sub : T ⊆ S) {j : ι} (hj : j ∈ T)
    (u : ι → A) (c r : ι → ℤ) :
    combination u (S.erase j) (eliminate T c r j) =
      r j • combination u S c - c j • combination u T r := by
  have remove : combination u (S.erase j) (eliminate T c r j) =
      combination u S (eliminate T c r j) := by
    apply Finset.sum_subset (Finset.erase_subset j S)
    intro i hi hn
    have eq : i = j := by
      by_contra h
      exact hn (Finset.mem_erase.mpr ⟨h, hi⟩)
    subst i
    simp [eliminate, hj, mul_comm]
  have extend : combination u S (fun i => if i ∈ T then r i else 0) = combination u T r := by
    unfold combination
    rw [← Finset.sum_subset sub (f := fun i => (if i ∈ T then r i else 0) • u i)
      (by intro i _ hi; simp [hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [remove, ← extend]
  simp only [combination, eliminate, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]

/-- Four-term tests detect every integer relation. The prime is chosen
from the order of the putative nonzero discrepancy. If that order is
infinite, addOrderOf is zero and every prime divides it. -/
theorem reduce_finset
    (rank : ∀ p : ℕ, p.Prime → (Finset.univ.filter (fun x : A => p • x = 0)).card ≤ p^3)
    (u : ι → A) (v : ι → B)
    (test : ∀ (S : Finset ι) (c : ι → ℤ), S.card ≤ 4 →
      (∑ i ∈ S, c i • u i) = 0 → (∑ i ∈ S, c i • v i) = 0)
    (S : Finset ι) (c : ι → ℤ) (h : (∑ i ∈ S, c i • u i) = 0) :
    (∑ i ∈ S, c i • v i) = 0 := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases small : S.card ≤ 4
    · exact test S c small h
    change combination v S c = 0
    change combination u S c = 0 at h
    by_contra bad
    have ne : addOrderOf (combination v S c) ≠ 1 := by simpa using bad
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
    obtain ⟨r, hu, j, hj, nondiv⟩ := quadruple u T size hp (rank p hp)
    have hv : combination v T r = 0 := test T r size.le hu
    have short : combination u (S.erase j) (eliminate T c r j) = 0 := by
      rw [combination_eliminate sub hj, h, hu, smul_zero, smul_zero, sub_zero]
    have vanish : combination v (S.erase j) (eliminate T c r j) = 0 :=
      ih _ (Finset.erase_ssubset (sub hj)) _ short
    rw [combination_eliminate sub hj, hv, smul_zero, sub_zero] at vanish
    exact nondiv ((Int.natCast_dvd_natCast.mpr hd).trans
      (addOrderOf_dvd_iff_zsmul_eq_zero.mpr vanish))

theorem reduce {A B ι : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype ι]
    (rank : ∀ p : ℕ, p.Prime → (Finset.univ.filter (fun x : A => p • x = 0)).card ≤ p^3)
    (u : ι → A) (v : ι → B)
    (test : ∀ (S : Finset ι) (c : ι → ℤ), S.card ≤ 4 →
      (∑ i ∈ S, c i • u i) = 0 → (∑ i ∈ S, c i • v i) = 0)
    (S : Finset ι) (c : ι → ℤ) (h : (∑ i ∈ S, c i • u i) = 0) :
    (∑ i ∈ S, c i • v i) = 0 :=
  reduce_finset rank u v test S c h

end
end PairLab.Short
