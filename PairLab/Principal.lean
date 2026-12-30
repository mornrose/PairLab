module

public import PairLab.CompleteGraded
public import PairLab.OreField
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
For a central regular element π, the symbols of the π-adic filtration
are the homogeneous monomials over R/πR. No multiplicative section of
the residue homomorphism is needed.
-/
namespace PairLab.Principal
open Polynomial
noncomputable section

variable {R P : Type} [Ring R] [CommRing P] (π : R)

def level (n : ℕ) : AddSubgroup R where
  carrier := {x | ∃ y, x = π ^ n * y}
  zero_mem' := ⟨0, (mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x+y, (mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, (mul_neg _ _).symm⟩

theorem down (n : ℕ) : level π (n+1) ≤ level π n := by
  rintro _ ⟨x, rfl⟩
  exact ⟨π * x, by rw [pow_succ, mul_assoc]⟩

theorem product (center : ∀ x, π * x = x * π) (i j : ℕ) (x y : R) :
    π ^ i * x * (π ^ j * y) = π ^ (i+j) * (x * y) := by
  have h : π ^ j * x = x * π ^ j := (show Commute π x from center x).pow_left j
  calc
    _ = π ^ i * ((x * π ^ j) * y) := by rw [mul_assoc, mul_assoc x]
    _ = _ := by rw [← h, pow_add]; simp only [mul_assoc]

theorem level_mul (center : ∀ x, π * x = x * π) (i j : ℕ) {x y : R}
    (hx : x ∈ level π i) (hy : y ∈ level π j) : x * y ∈ level π (i+j) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u * v, product π center i j u v⟩

variable (reg : ∀ x, π * x = 0 → x = 0)

include reg in
theorem cancel (n : ℕ) {x y : R} (h : π ^ n * x = π ^ n * y) : x = y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_assoc, mul_assoc] at h
    exact sub_eq_zero.mp (reg _ (by rw [mul_sub, h, sub_self]))

/-- Divide on the left by π^n only on the subgroup where division exists. -/
def unscale (reg : ∀ x, π * x = 0 → x = 0) (n : ℕ) : level π n →+ R where
  toFun x := x.property.choose
  map_zero' := by
    apply cancel π reg n
    exact (0 : level π n).property.choose_spec.symm.trans (mul_zero _).symm
  map_add' x y := by
    apply cancel π reg n
    rw [mul_add, ← x.property.choose_spec, ← y.property.choose_spec]
    exact (x + y).property.choose_spec.symm

theorem unscale_spec (n : ℕ) (x : level π n) : π ^ n * unscale π reg n x = x.val :=
  x.property.choose_spec.symm

theorem unscale_mul (center : ∀ x, π * x = x * π) (i j : ℕ)
    (x : level π i) (y : level π j) :
    unscale π reg (i+j) ⟨x.val * y.val, level_mul π center i j x.property y.property⟩ =
      unscale π reg i x * unscale π reg j y := by
  apply cancel π reg (i+j)
  rw [unscale_spec, ← product π center, unscale_spec, unscale_spec]

def symbol (q : R →+* P) (n : ℕ) : level π n →+ P[X] :=
  (monomial n).toAddMonoidHom.comp (q.toAddMonoidHom.comp (unscale π reg n))

theorem symbol_apply (q : R →+* P) (n : ℕ) (x : level π n) :
    symbol π reg q n x = monomial n (q (unscale π reg n x)) := rfl

theorem symbol_zero (q : R →+* P) (ker : ∀ x, q x = 0 ↔ ∃ y, x = π * y)
    (n : ℕ) (x : level π n) :
    symbol π reg q n x = 0 ↔ x.val ∈ level π (n+1) := by
  rw [symbol_apply, monomial_eq_zero_iff, ker]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [pow_succ, mul_assoc, ← hy, unscale_spec]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, cancel π reg n (by rw [unscale_spec, hy, pow_succ, mul_assoc])⟩

def project (n : ℕ) : P[X] →+ P[X] where
  toFun p := monomial n (p.coeff n)
  map_zero' := by simp
  map_add' x y := by rw [coeff_add, map_add]

theorem project_monomial (n d : ℕ) (p : P[X]) (a : P) :
    project n (p * monomial d a) =
      if d ≤ n then project (n-d) p * monomial d a else 0 := by
  by_cases h : d ≤ n
  · rw [ite_eq_left h]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel]
    change monomial (k+d) ((p * monomial d a).coeff (k+d)) = monomial k (p.coeff k) * _
    rw [coeff_mul_monomial, monomial_mul_monomial]
  · rw [ite_eq_right h]
    change monomial n ((p * monomial d a).coeff n) = 0
    rw [← show C a * X ^ d = monomial d a from C_mul_X_pow_eq_monomial, ← mul_assoc,
      coeff_mul_X_pow', ite_eq_right h, map_zero]

def data (center : ∀ x, π * x = x * π) (reg : ∀ x, π * x = 0 → x = 0)
    (q : R →+* P) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ ∃ y, x = π * y)
    (sep : ∀ x, (∀ n : ℕ, ∃ y, x = π ^ n * y) → x = 0)
    (complete : ∀ u : ℕ → R, (∀ n : ℕ, ∃ y, u (n+1) - u n = π ^ n * y) →
      ∃ x, ∀ n : ℕ, ∃ y, x - u n = π ^ n * y) :
    CompleteGraded.Data R P[X] where
  F := level π
  full x := ⟨x, by simp⟩
  step := down π
  sep := sep
  complete := complete
  mul := level_mul π center
  lead := symbol π reg q
  ker := symbol_zero π reg q ker
  lead_mul i j x y := by
    rw [symbol_apply, symbol_apply, symbol_apply, unscale_mul π reg center,
      map_mul, monomial_mul_monomial]
  proj := project
  fixed n x := by
    rw [symbol_apply]
    exact congrArg (monomial n) (coeff_monomial_same _ _)
  lift n p := by
    obtain ⟨y, hy⟩ := onto (p.coeff n)
    let x : level π n := ⟨π ^ n * y, y, rfl⟩
    have h : unscale π reg n x = y := cancel π reg n (unscale_spec π reg n x)
    exact ⟨x, by rw [symbol_apply, h, hy]; rfl⟩
  component n d c x := project_monomial n d c (q (unscale π reg d x))

/-- An onto residue map to a commutative Noetherian domain, with central
regular generator of its kernel and complete separated powers, gives
an embedding of the original ring into a division ring. -/
theorem embed {R P : Type} [Ring R] [CommRing P] [IsDomain P] [IsNoetherianRing P]
    (π : R) (center : ∀ x, π * x = x * π) (reg : ∀ x, π * x = 0 → x = 0)
    (q : R →+* P) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ ∃ y, x = π * y)
    (sep : ∀ x, (∀ n : ℕ, ∃ y, x = π ^ n * y) → x = 0)
    (complete : ∀ u : ℕ → R, (∀ n : ℕ, ∃ y, u (n+1) - u n = π ^ n * y) →
      ∃ x, ∀ n : ℕ, ∃ y, x - u n = π ^ n * y) :
    ∃ (D : Type) (_ : DivisionRing D) (e : R →+* D), Function.Injective e := by
  let F := data π center reg q onto ker sep complete
  let : Nontrivial R := ⟨0, 1, fun h => zero_ne_one
    (show (0 : P) = 1 by simpa only [map_zero, map_one] using congrArg q h)⟩
  let : IsDomain R := F.domain
  let : IsNoetherian R R := F.noetherian
  exact OreField.embed R

end
end PairLab.Principal
