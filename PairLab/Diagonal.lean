module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
An explicit linear change of coordinates for every nonsingular ternary
diagonal form over the field of five elements. Only the choice of a pair
in the same square class uses enumeration of the coefficients.
-/
namespace PairLab.Diagonal

abbrev F := ZMod 5
abbrev V := Fin 3 → F

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def diag (a b c : F) (x y : V) : F :=
  a * x 0 * y 0 + b * x 1 * y 1 + c * x 2 * y 2

def standard (d : F) (x y : V) : F :=
  x 0 * y 2 + x 2 * y 0 + d * x 1 * y 1

abbrev Same (a b : F) := b = a ∨ b = -a

theorem pair_exists : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    Same a b ∨ Same a c ∨ Same c b := by decide

/-- If the two coefficients agree, multiply the second coordinate by
two, whose square is −1. Otherwise the pair already has opposite signs. -/
def ratio (a b : F) := if b = a then (2 : F) else 1

theorem ratio_ne (a b : F) : ratio a b ≠ 0 := by
  unfold ratio
  split <;> decide

theorem ratio_sq {a b : F} (h : Same a b) : b = -(a * ratio a b ^ 2) := by
  unfold ratio
  split
  next he =>
    rw [show (2 : F)^2 = -1 by decide, he]
    ring
  next hn => rw [h.resolve_left hn]; ring

private theorem half_add (x y : F) : 3 * ((x + y) + (x - y)) = x := by
  calc
    _ = (3 * 2 : F) * x := by ring
    _ = x := by rw [show (3 * 2 : F) = 1 by decide, one_mul]

private theorem half_sub (x y : F) : 3 * ((x + y) - (x - y)) = y := by
  calc
    _ = (3 * 2 : F) * y := by ring
    _ = y := by rw [show (3 * 2 : F) = 1 by decide, one_mul]

/-- Send the two scaled null coordinates to slots zero and two, and
move the remaining orthogonal coordinate to slot one. Here 3 = 1/2. -/
def splitPair (a q : F) (ha : a ≠ 0) (hq : q ≠ 0) : V ≃ₗ[F] V where
  toFun x := ![x 0 + q * x 1, x 2, (3*a) * (x 0 - q * x 1)]
  invFun y := ![3 * (y 0 + (3*a)⁻¹ * y 2),
    q⁻¹ * (3 * (y 0 - (3*a)⁻¹ * y 2)), y 1]
  map_add' := by
    intro x y
    funext k
    fin_cases k <;> simp <;> ring
  map_smul' := by
    intro t x
    funext k
    fin_cases k <;> simp <;> ring
  left_inv := by
    intro x
    have hu : 3 * a ≠ 0 := mul_ne_zero (by decide) ha
    funext k
    fin_cases k
    · change 3 * ((x 0 + q * x 1) + (3*a)⁻¹ * ((3*a) * (x 0 - q * x 1))) = x 0
      rw [inv_mul_cancel_left₀ hu, half_add]
    · change q⁻¹ * (3 * ((x 0 + q * x 1) - (3*a)⁻¹ * ((3*a) * (x 0 - q * x 1)))) = x 1
      rw [inv_mul_cancel_left₀ hu, half_sub, inv_mul_cancel_left₀ hq]
    · rfl
  right_inv := by
    intro y
    have hu : 3 * a ≠ 0 := mul_ne_zero (by decide) ha
    let t := (3*a)⁻¹ * y 2
    funext k
    fin_cases k
    · change 3 * (y 0 + t) + q * (q⁻¹ * (3 * (y 0 - t))) = y 0
      rw [mul_inv_cancel_left₀ hq, ← mul_add, half_add]
    · rfl
    · change (3*a) * (3 * (y 0 + t) - q * (q⁻¹ * (3 * (y 0 - t)))) = y 2
      rw [mul_inv_cancel_left₀ hq, ← mul_sub, half_sub]
      exact mul_inv_cancel_left₀ hu _

def paired (a b : F) (ha : a ≠ 0) := splitPair a (ratio a b) ha (ratio_ne a b)

theorem paired_eq (a b d : F) (ha : a ≠ 0) (h : Same a b) (x y : V) :
    diag a b d x y = standard d (paired a b ha x) (paired a b ha y) := by
  let q := ratio a b
  have hq : b = -(a * q ^ 2) := ratio_sq h
  change a * x 0 * y 0 + b * x 1 * y 1 + d * x 2 * y 2 =
    (x 0 + q * x 1) * ((3*a) * (y 0 - q * y 1)) +
    (3*a) * (x 0 - q * x 1) * (y 0 + q * y 1) + d * x 2 * y 2
  calc
    _ = (3*2 : F) * (a * x 0 * y 0 - a * q^2 * x 1 * y 1) + d * x 2 * y 2 := by
      rw [show (3*2 : F) = 1 by decide, hq]
      ring
    _ = _ := by ring

def middle (a b c : F) : F := if Same a b then c else if Same a c then b else a

def swap (i j : Fin 3) : V ≃ₗ[F] V :=
  LinearEquiv.funCongrLeft F F (Equiv.swap i j)

/-- The choice of the pair and the surviving coefficient are deterministic. -/
def changeBasis (a b c : F) (ha : a ≠ 0) (hc : c ≠ 0) : V ≃ₗ[F] V :=
  if Same a b then paired a b ha
  else if Same a c then (swap 1 2).trans (paired a c ha)
  else (swap 0 2).trans (paired c b hc)

theorem middle_ne {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    middle a b c ≠ 0 := by
  unfold middle
  split_ifs <;> assumption

theorem changeBasis_eq (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (x y : V) :
    diag a b c x y = standard (middle a b c)
      (changeBasis a b c ha hc x) (changeBasis a b c ha hc y) := by
  by_cases hab : Same a b
  · simpa only [middle, changeBasis, ite_eq_left hab] using paired_eq a b c ha hab x y
  by_cases hac : Same a c
  · simp only [middle, changeBasis, ite_eq_right hab, ite_eq_left hac,
      LinearEquiv.trans_apply, ← paired_eq a c b ha hac]
    change diag a b c x y = a * x 0 * y 0 + c * x 2 * y 2 + b * x 1 * y 1
    unfold diag
    ring
  have hcb := ((pair_exists a b c ha hb hc).resolve_left hab).resolve_left hac
  simp only [middle, changeBasis, ite_eq_right hab, ite_eq_right hac,
    LinearEquiv.trans_apply, ← paired_eq c b a hc hcb]
  change diag a b c x y = c * x 2 * y 2 + b * x 1 * y 1 + a * x 0 * y 0
  unfold diag
  ring

theorem normal_form (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ d : F, d ≠ 0 ∧ ∃ e : V ≃ V, e 0 = 0 ∧
      ∀ x y : V, diag a b c x y = standard d (e x) (e y) :=
  ⟨middle a b c, middle_ne ha hb hc, (changeBasis a b c ha hc).toEquiv,
    map_zero (changeBasis a b c ha hc), changeBasis_eq a b c ha hb hc⟩

theorem inverse_eq (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (x y : V) :
    diag a b c ((changeBasis a b c ha hc).symm x) ((changeBasis a b c ha hc).symm y) =
      standard (middle a b c) x y := by
  rw [changeBasis_eq a b c ha hb hc, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- A diagonal-form isometry in the original coordinates acts by a
standard-form isometry in the new coordinates. -/
theorem conjugate_preserves (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (f : V → V) (hf : ∀ x y, diag a b c (f x) (f y) = diag a b c x y) (x y : V) :
    let e := changeBasis a b c ha hc
    standard (middle a b c) (e (f (e.symm x))) (e (f (e.symm y))) =
      standard (middle a b c) x y := by
  dsimp only
  rw [← changeBasis_eq a b c ha hb hc, hf, inverse_eq a b c ha hb hc]

end PairLab.Diagonal
