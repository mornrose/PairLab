module

public import PairLab.Counts
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Counting unordered clusters modulo the period lattice. The equivalence
relation uses the actual sets of lattice sites, before reduction to the cell.
Different sites of a cluster may have the same residue. -/

namespace PairLab.Unordered
open Geometry
noncomputable section
open scoped Classical

variable {n : ℕ} {S : Finset (Fin n → Lattice)} {x y z : Fin n → Lattice}

private theorem red_add (u v : Lattice) :
    CRT.reducePoint (u + v) = CRT.reducePoint u + CRT.reducePoint v := by
  simp only [CRT.reducePoint, Pi.add_apply, Int.cast_add, Prod.mk_add_mk]

private theorem red_sub (u v : Lattice) :
    CRT.reducePoint (u - v) = CRT.reducePoint u - CRT.reducePoint v := by
  simp only [CRT.reducePoint, Pi.sub_apply, Int.cast_sub, Prod.mk_sub_mk]

/-- Translation by a period carries one unordered support onto the other. -/
def SameOrbit (x y : Fin n → Lattice) : Prop :=
  ∃ t : Lattice, CRT.reducePoint t = 0 ∧
    ∀ p : Lattice, p ∈ Set.range x ↔ p + t ∈ Set.range y

theorem SameOrbit.refl (x : Fin n → Lattice) : SameOrbit x x :=
  ⟨0, by simp [CRT.reducePoint], fun p => by rw [add_zero]⟩

theorem SameOrbit.symm (h : SameOrbit x y) : SameOrbit y x := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨-t, ?_, fun p => ?_⟩
  · simpa [ht, show CRT.reducePoint 0 = 0 by simp [CRT.reducePoint]] using red_sub 0 t
  · simpa using (h (p + -t)).symm

theorem SameOrbit.trans (h : SameOrbit x y) (g : SameOrbit y z) : SameOrbit x z := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨u, hu, g⟩ := g
  exact ⟨t + u, by rw [red_add, ht, hu, add_zero],
    fun p => by rw [← add_assoc]; exact (h p).trans (g (p + t))⟩

theorem translated_permutation (x : Fin n → Lattice) (σ : Equiv.Perm (Fin n))
    (t : Lattice) (ht : CRT.reducePoint t = 0) :
    SameOrbit x (fun i => x (σ i) + t) := by
  refine ⟨t, ht, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ.symm i, by simp⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ i, add_right_cancel hi⟩

theorem SameOrbit.permutation (h : SameOrbit x y) (hy : Function.Injective y) :
    ∃ (σ : Equiv.Perm (Fin n)) (t : Lattice), CRT.reducePoint t = 0 ∧
      y = fun i => x (σ i) + t := by
  obtain ⟨t, ht, h⟩ := h
  have pre (i : Fin n) : ∃ j, x j + t = y i := by
    have hi : y i - t ∈ Set.range x := (h _).mpr ⟨i, (sub_add_cancel _ _).symm⟩
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, by rw [hj, sub_add_cancel]⟩
  choose f hf using pre
  have fi : Function.Injective f := by
    intro i j hij
    apply hy
    rw [← hf i, ← hf j, hij]
  exact ⟨Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩, t, ht,
    funext fun i => (hf i).symm⟩

/-- A finite nonempty set of actual lattice points has no nonzero period. -/
theorem shift_zero (A : Finset Lattice) (hne : A.Nonempty) (t : Lattice)
    (maps : ∀ p ∈ A, p + t ∈ A) : t = 0 := by
  have hn : (A.card : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  funext i
  have h := congrFun (shift_annihilated A t maps) i
  rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left hn

def orbit (S : Finset (Fin n → Lattice)) (x : Fin n → Lattice) :=
  S.filter (SameOrbit x)

theorem mem_orbit : y ∈ orbit S x ↔ y ∈ S ∧ SameOrbit x y := Finset.mem_filter

def pick (A : Finset (Fin n → Lattice)) : Fin n → Lattice :=
  if h : A.Nonempty then h.choose else 0

def representative (S : Finset (Fin n → Lattice)) (x : Fin n → Lattice) :=
  pick (orbit S x)

private theorem rep_spec (hx : x ∈ S) :
    representative S x ∈ S ∧ SameOrbit x (representative S x) := by
  have hn : (orbit S x).Nonempty := ⟨x, mem_orbit.mpr ⟨hx, .refl x⟩⟩
  apply mem_orbit.mp
  unfold representative pick
  rw [dite_eq_left hn]
  exact hn.choose_spec

private theorem rep_eq (S : Finset (Fin n → Lattice)) (h : SameOrbit x y) :
    representative S x = representative S y := by
  apply congrArg pick
  ext z
  rw [mem_orbit, mem_orbit]
  exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

/-- One ordered member of each orbit occurring in S. -/
def representatives (S : Finset (Fin n → Lattice)) := S.image (representative S)

theorem representatives_subset (S : Finset (Fin n → Lattice)) : representatives S ⊆ S := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact (rep_spec hy).1

private theorem rep_fixed (hx : x ∈ representatives S) : representative S x = x := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact (rep_eq S (rep_spec hy).2).symm

theorem unique_representative (hx : x ∈ S) :
    ∃! y, y ∈ representatives S ∧ SameOrbit x y := by
  refine ⟨representative S x, ⟨Finset.mem_image_of_mem _ hx, (rep_spec hx).2⟩, ?_⟩
  rintro y ⟨hy, h⟩
  exact (rep_fixed hy).symm.trans (rep_eq S h).symm

theorem sum_orbits (S : Finset (Fin n → Lattice)) (f : (Fin n → Lattice) → ℝ) :
    (∑ x ∈ S, f x) = ∑ x ∈ representatives S, ∑ y ∈ orbit S x, f y := by
  have maps : ∀ x ∈ S, representative S x ∈ representatives S :=
    fun _ hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to maps f]
  apply Finset.sum_congr rfl
  intro x hx
  suffices S.filter (fun y => representative S y = x) = orbit S x by rw [this]
  ext y
  rw [Finset.mem_filter, mem_orbit]
  refine and_congr_right fun hy => ⟨?_, ?_⟩
  · intro he
    rw [← he]
    exact (rep_spec hy).2.symm
  · intro h
    exact (rep_eq S h).symm.trans (rep_fixed hx)

variable [NeZero n] {rep : CRT.Cell → Lattice}

def normalize (rep : CRT.Cell → Lattice) (x : Fin n → Lattice) (i : Fin n) : Lattice :=
  x i - x 0 + rep (CRT.reducePoint (x 0))

structure Family (rep : CRT.Cell → Lattice) (S : Finset (Fin n → Lattice)) : Prop where
  right : ∀ t, CRT.reducePoint (rep t) = t
  inj : ∀ x ∈ S, Function.Injective x
  base : ∀ x ∈ S, rep (CRT.reducePoint (x 0)) = x 0
  closed : ∀ x ∈ S, ∀ σ : Equiv.Perm (Fin n), normalize rep (x ∘ σ) ∈ S

def offset (rep : CRT.Cell → Lattice) (x : Fin n → Lattice) :=
  rep (CRT.reducePoint (x 0)) - x 0

theorem offset_period (right : ∀ t, CRT.reducePoint (rep t) = t) (x : Fin n → Lattice) :
    CRT.reducePoint (offset rep x) = 0 := by
  rw [offset, red_sub, right, sub_self]

theorem normalize_eq (rep : CRT.Cell → Lattice) (x : Fin n → Lattice) :
    normalize rep x = fun i => x i + offset rep x := by
  funext i
  unfold normalize offset
  abel

theorem normalize_injective (rep : CRT.Cell → Lattice) (hx : Function.Injective x) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => normalize rep (x ∘ σ)) := by
  intro σ τ h
  let A := Finset.univ.image x
  have hn : A.Nonempty := ⟨x 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have he (i : Fin n) : x (σ i) + offset rep (x ∘ σ) = x (τ i) + offset rep (x ∘ τ) := by
    simpa only [normalize_eq, Function.comp_apply] using congrFun h i
  have zero : offset rep (x ∘ σ) - offset rep (x ∘ τ) = 0 := by
    apply shift_zero A hn
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [← add_sub_assoc, he i, add_sub_cancel_right]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  apply Equiv.ext
  intro i
  apply hx
  exact add_right_cancel ((he i).trans (by rw [sub_eq_zero.mp zero]))

theorem orbit_eq_image (h : Family rep S) (hx : x ∈ S) :
    orbit S x = Finset.univ.image (fun σ : Equiv.Perm (Fin n) => normalize rep (x ∘ σ)) := by
  ext y
  rw [mem_orbit, Finset.mem_image]
  constructor
  · rintro ⟨hy, hxy⟩
    obtain ⟨σ, t, ht, he⟩ := hxy.permutation (h.inj y hy)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    have fix : normalize rep y = y := by
      funext i
      rw [normalize, h.base y hy, sub_add_cancel]
    refine Eq.trans ?_ fix
    rw [he]
    funext i
    simp only [normalize, Function.comp_apply, red_add, ht, add_zero, add_sub_add_right_eq_sub]
  · rintro ⟨σ, _, rfl⟩
    refine ⟨h.closed x hx σ, ?_⟩
    rw [normalize_eq]
    exact translated_permutation x σ _ (offset_period h.right _)

theorem orbit_card (h : Family rep S) (hx : x ∈ S) : (orbit S x).card = n.factorial := by
  rw [orbit_eq_image h hx, Finset.card_image_of_injective _ (normalize_injective rep (h.inj x hx)),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem sum_permutations (h : Family rep S) (f : (Fin n → Lattice) → ℝ) :
    (∑ x ∈ S, f x) = ∑ x ∈ representatives S,
      ∑ σ : Equiv.Perm (Fin n), f (normalize rep (x ∘ σ)) := by
  rw [sum_orbits]
  apply Finset.sum_congr rfl
  intro x hx
  have mem := representatives_subset S hx
  rw [orbit_eq_image h mem, Finset.sum_image (normalize_injective rep (h.inj x mem)).injOn]

theorem sum_factorial (h : Family rep S) (f : (Fin n → Lattice) → ℝ)
    (hinv : ∀ x ∈ S, ∀ (σ : Equiv.Perm (Fin n)) (t : Lattice), CRT.reducePoint t = 0 →
      f (fun i => x (σ i) + t) = f x) :
    (∑ x ∈ S, f x) = (n.factorial : ℝ) * ∑ x ∈ representatives S, f x := by
  rw [sum_permutations h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have eq (σ : Equiv.Perm (Fin n)) : f (normalize rep (x ∘ σ)) = f x := by
    rw [normalize_eq]
    exact hinv x (representatives_subset S hx) σ _ (offset_period h.right _)
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

end
end PairLab.Unordered
