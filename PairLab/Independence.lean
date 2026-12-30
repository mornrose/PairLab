module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Linear independence under separating endomorphisms. An elimination
step changes the coefficients, so all endomorphisms must fix the
eigenvalues of all the other endomorphisms. The endomorphisms themselves
need not commute and no single endomorphism must separate the whole family.
-/
namespace PairLab.Independence
open scoped Classical

variable {H J R A : Type*} [CommRing A] [IsDomain A]

/-- Independence with coefficients in the common fixed subring. -/
theorem fixed_coefficients (v : H → A) (nz : ∀ h, v h ≠ 0)
    (σ : J → A →+* A) (χ : J → H → A)
    (eig : ∀ i t, σ i (v t) = χ i t * v t)
    (sep : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h)
    (fixed : ∀ i j t, σ i (χ j t) = χ j t)
    (S : Finset H) (c : H → A) (hc : ∀ i t, σ i (c t) = c t)
    (sum : (∑ t ∈ S, c t * v t) = 0) :
    ∀ g ∈ S, c g = 0 := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    intro g hg
    by_cases only : ∀ h ∈ S, g = h
    · rw [Finset.sum_eq_single_of_mem g hg] at sum
      · exact (mul_eq_zero.mp sum).resolve_right (nz g)
      · exact fun h hh hne => (hne (only h hh).symm).elim
    push Not at only
    obtain ⟨h, hh, hne⟩ := only
    obtain ⟨i, hi⟩ := sep g h hne
    let c' (t : H) := (χ i t - χ i h) * c t
    have fixed' (j : J) (t : H) : σ j (c' t) = c' t := by
      simp only [c', map_mul, map_sub, fixed, hc]
    have sum' : (∑ t ∈ S.erase h, c' t * v t) = 0 := by
      calc
        _ = ∑ t ∈ S, c' t * v t := by
          apply Finset.sum_subset (Finset.erase_subset _ _)
          intro t ht he
          have : t = h := by_contra fun hne => he (Finset.mem_erase.mpr ⟨hne, ht⟩)
          simp [this, c']
        _ = σ i (∑ t ∈ S, c t * v t) - χ i h * (∑ t ∈ S, c t * v t) := by
          rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          rw [map_mul, hc, eig]
          unfold c'
          ring
        _ = 0 := by rw [sum, map_zero, mul_zero, sub_zero]
    have hz := ih _ (Finset.erase_ssubset hh) c' fixed' sum' g (Finset.mem_erase.mpr ⟨hne, hg⟩)
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi)

/-- An additive observation of the operators suffices to rule out every
nontrivial integral relation in their original, possibly noncommutative ring. -/
theorem independent {H J R A : Type*} [Ring R] [CommRing A] [IsDomain A] [CharZero A]
    (f : H → R) (ev : R →+ A) (nz : ∀ h, ev (f h) ≠ 0)
    (σ : J → A →+* A) (χ : J → H → A)
    (eig : ∀ i t, σ i (ev (f t)) = χ i t * ev (f t))
    (sep : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h)
    (fixed : ∀ i j t, σ i (χ j t) = χ j t)
    (c : H →₀ ℤ) (hc : c.sum (fun h n => n • f h) = 0) : c = 0 := by
  have sum : (∑ t ∈ c.support, (c t : A) * ev (f t)) = 0 := by
    have h := congrArg ev hc
    simp only [Finsupp.sum, map_sum, map_zsmul, map_zero] at h
    simpa only [zsmul_eq_mul] using h
  have zero := fixed_coefficients (fun t => ev (f t)) nz σ χ eig sep fixed c.support
    (fun t => (c t : A)) (fun i t => map_intCast (σ i) _) sum
  ext t
  by_cases ht : t ∈ c.support
  · exact Int.cast_eq_zero.mp (zero t ht)
  exact Finsupp.notMem_support_iff.mp ht

end PairLab.Independence
