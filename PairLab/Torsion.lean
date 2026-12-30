module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
The congruence argument for torsion. A matrix whose reduction has order
dividing 25 cannot have nontrivial order prime to 5. Excluding order 5
over the ambient rational matrices then excludes every remaining period.
-/
namespace PairLab.Torsion

abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {R : Type*} [CommRing R]

/-- Matrix entries are detected by any injective coefficient map. -/
theorem noFive_of_embedding (ι : R →+* ℚ) (hι : Function.Injective ι)
    (noFive : ∀ M : Mat ℚ, M ^ 5 = 1 → M = 1) (A : Mat R) (hA : A ^ 5 = 1) :
    A = 1 := by
  have h : ι.mapMatrix A = ι.mapMatrix (1 : Mat R) := by
    rw [map_one]
    apply noFive
    rw [← map_pow, hA, map_one]
  ext i j
  exact hι (congrArg (fun M : Mat ℚ => M i j) h)

theorem reduction_one (ρ : R →+* ZMod 5) (A : Mat R) (hρ : ρ.mapMatrix A ^ 25 = 1)
    {n : ℕ} (hn : ¬ 5 ∣ n) (hA : A ^ n = 1) : ρ.mapMatrix A = 1 := by
  have cop : Nat.Coprime 25 n :=
    ((show Nat.Prime 5 from by decide).coprime_iff_not_dvd.mpr hn).pow_left 2
  have hp : ρ.mapMatrix A ^ n = 1 := by rw [← map_pow, hA, map_one]
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  rw [← cop.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hρ) (orderOf_dvd_of_pow_eq_one hp)

/-- The geometric sum reduces to n times the identity. The determinant
need only be nonzero in R, and need not be a unit. -/
theorem sum_det_ne_zero (ρ : R →+* ZMod 5) (A : Mat R) (h : ρ.mapMatrix A = 1)
    {n : ℕ} (hn : ¬ 5 ∣ n) : (∑ i ∈ Finset.range n, A ^ i).det ≠ 0 := by
  have hs : ρ.mapMatrix (∑ i ∈ Finset.range n, A ^ i) =
      (n : ZMod 5) • (1 : Mat (ZMod 5)) := by
    simp only [map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  have hn' : (n : ZMod 5) ≠ 0 := fun hz => hn ((ZMod.natCast_eq_zero_iff n 5).mp hz)
  intro hd
  have he := congrArg ρ hd
  rw [RingHom.map_det, hs, Matrix.det_smul, Matrix.det_one, mul_one, map_zero] at he
  exact pow_ne_zero _ hn' he

variable [IsDomain R]

theorem cancel_right {X Y : Mat R} (h : X * Y = 0) (hd : Y.det ≠ 0) : X = 0 := by
  have he : Y.det • X = 0 := by
    have hp := congrArg (fun M : Mat R => M * Y.adjugate) h
    simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.zero_mul] using hp
  ext i j
  have hij : Y.det * X i j = 0 := congrArg (fun M : Mat R => M i j) he
  exact (mul_eq_zero.mp hij).resolve_left hd

theorem prime_to_five (ρ : R →+* ZMod 5) (A : Mat R) (hρ : ρ.mapMatrix A ^ 25 = 1)
    {n : ℕ} (hn : ¬ 5 ∣ n) (hA : A ^ n = 1) : A = 1 := by
  have hd := sum_det_ne_zero ρ A (reduction_one ρ A hρ hn hA) hn
  exact sub_eq_zero.mp (cancel_right (by rw [mul_geom_sum, hA, sub_self]) hd)

theorem involution (ρ : R →+* ZMod 5) (A : Mat R) (hρ : ρ.mapMatrix A ^ 25 = 1)
    (hA : A ^ 2 = 1) : A = 1 :=
  prime_to_five ρ A hρ (by decide : ¬ 5 ∣ 2) hA

/-- Remove factors of 5 from a positive period, then use the determinant
argument. A period need not be the least positive order. -/
theorem finite_order (ρ : R →+* ZMod 5)
    (noFive : ∀ M : Mat R, M ^ 5 = 1 → M = 1)
    (A : Mat R) (hρ : ρ.mapMatrix A ^ 25 = 1) {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) :
    A = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 5 ∣ n
    · obtain ⟨m, hm⟩ := h
      have hp : (A ^ m) ^ 5 = 1 := by rw [← pow_mul, Nat.mul_comm m, ← hm, hA]
      exact ih m (by omega) (by omega) (noFive _ hp)
    · exact prime_to_five ρ A hρ h hA

end PairLab.Torsion
