module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
The dimension obstruction for rational matrices of prime order. For prime p, a
nonidentity solution of A^p = 1 needs dimension at least p−1. No minimal
polynomial of a matrix is assumed irreducible.
-/
namespace PairLab.NoFive
open Polynomial

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem minpoly_bound (A : Matrix ι ι ℚ) :
    (minpoly ℚ A).natDegree ≤ Fintype.card ι :=
  (natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero).trans_eq
    A.charpoly_natDegree_eq_dim

/-- In this range the cyclotomic factor of X^p − 1 is too large to
occur in the minimal polynomial, hence is relatively prime to it. -/
theorem cyclotomic_coprime {p : ℕ} (hp : p.Prime) (hd : Fintype.card ι < p - 1)
    (A : Matrix ι ι ℚ) : IsCoprime (cyclotomic p ℚ) (minpoly ℚ A) := by
  apply (Irreducible.coprime_iff_not_dvd (cyclotomic.irreducible_rat hp.pos)).mpr
  intro h
  have hn : minpoly ℚ A ≠ 0 :=
    ne_zero_of_dvd_ne_zero A.charpoly_monic.ne_zero A.minpoly_dvd_charpoly
  have hle := (natDegree_le_of_dvd h hn).trans (minpoly_bound A)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hle
  exact hd.not_ge hle

theorem no_prime {p : ℕ} (hp : p.Prime) (hd : Fintype.card ι < p - 1)
    (A : Matrix ι ι ℚ) (h : A ^ p = 1) : A = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : minpoly ℚ A ∣ (X ^ p - 1 : ℚ[X]) := by
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, map_one, h, sub_self]
  rw [← cyclotomic_prime_mul_X_sub_one ℚ p] at hdiv
  have hlin : minpoly ℚ A ∣ (X - 1 : ℚ[X]) :=
    (cyclotomic_coprime hp hd A).symm.dvd_of_dvd_mul_left hdiv
  have hv := aeval_eq_zero_of_dvd_aeval_eq_zero hlin (minpoly.aeval ℚ A)
  rwa [map_sub, aeval_X, map_one, sub_eq_zero] at hv

theorem no_five (A : Matrix (Fin 3) (Fin 3) ℚ) (h : A^5 = 1) : A = 1 :=
  no_prime (p := 5) (by decide) (by rw [Fintype.card_fin]; decide) A h

theorem no_five_power (A : Matrix (Fin 3) (Fin 3) ℚ) (k : ℕ)
    (h : A ^ (5 ^ k) = 1) : A = 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul] at h
    exact ih (no_five _ h)

end PairLab.NoFive
