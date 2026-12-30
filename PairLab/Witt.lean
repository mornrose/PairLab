module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The point stabilizer in a three-dimensional Witt basis over F₅.
Pairwise preservation of the form and the image of e determine the
coordinates. The arguments apply to plain functions without assumptions
of additivity, surjectivity, or invertibility.
-/
namespace PairLab.Witt

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev F := ZMod 5
abbrev V := Fin 3 → F

def B (a : F) (x y : V) := x 0 * y 2 + x 2 * y 0 + a * x 1 * y 1
def e : V := ![1, 0, 0]
def m : V := ![0, 1, 0]
def d : V := ![0, 0, 1]

def σ (f : V → V) : F := f m 1

variable {a : F} {f g : V → V}

theorem third (hf : ∀ x y, B a (f x) (f y) = B a x y) (he : f e = e) (x : V) :
    f x 2 = x 2 := by
  have h := hf e x
  rw [he] at h
  simpa [B, e] using h

theorem σ_sq (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y) (he : f e = e) :
    σ f * σ f = 1 := by
  have h := hf m m
  simp only [B, third hf he] at h
  apply mul_left_cancel₀ ha
  simpa [m, σ, mul_assoc] using h

theorem σ_pm (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y) (he : f e = e) :
    σ f = 1 ∨ σ f = -1 :=
  sq_eq_one_iff.mp (by rw [sq, σ_sq ha hf he])

theorem middle (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y) (he : f e = e)
    (x : V) : f x 1 = σ f * x 1 + f d 1 * x 2 := by
  have hs := σ_sq ha hf he
  have hn : σ f ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    exact zero_ne_one hs
  have step (v : V) : v 2 * f m 0 + a * f v 1 * σ f = a * v 1 := by
    have h := hf v m
    simp only [B, third hf he] at h
    simpa [m, σ] using h
  have hd : f m 0 + a * f d 1 * σ f = 0 := by simpa [d] using step d
  apply mul_left_cancel₀ (mul_ne_zero ha hn)
  linear_combination step x - x 2 * hd - a * x 1 * hs

/-- The middle diagonal entry gives the character on the stabilizer. -/
theorem σ_comp (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y) (he : f e = e)
    (hg : ∀ x y, B a (g x) (g y) = B a x y) (hge : g e = e) :
    σ (f ∘ g) = σ f * σ g := by
  change f (g m) 1 = σ f * g m 1
  rw [middle ha hf he, third hg hge]
  simp [m]

def half : F := 3
private theorem two_half : 2 * half = 1 := by decide

theorem first (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y) (he : f e = e)
    (x : V) :
    f x 0 = x 0 - a * σ f * f d 1 * x 1 - half * a * (f d 1) ^ 2 * x 2 := by
  have hx : f x 0 + x 2 * f d 0 + a * f x 1 * f d 1 = x 0 := by
    have h := hf x d
    simp only [B, third hf he] at h
    simpa [d] using h
  have hd : f d 0 + f d 0 + a * f d 1 * f d 1 = 0 := by
    have h := hf d d
    simp only [B, third hf he] at h
    simpa [d] using h
  rw [middle ha hf he x] at hx
  apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
  linear_combination 2 * hx - x 2 * hd + a * (f d 1) ^ 2 * x 2 * two_half

/-- The kernel of σ is parametrized by the additive group of F₅. -/
def shift (a t : F) (x : V) : V :=
  ![x 0 - a * t * x 1 - half * a * t ^ 2 * x 2, x 1 + t * x 2, x 2]

theorem shift_preserves (a t : F) (x y : V) :
    B a (shift a t x) (shift a t y) = B a x y := by
  simp [B, shift]
  linear_combination -a * t ^ 2 * x 2 * y 2 * two_half

theorem shift_fixes (a t : F) : shift a t e = e := by
  funext i
  fin_cases i <;> simp [shift, e]

theorem σ_shift (a t : F) : σ (shift a t) = 1 := by simp [σ, m, shift]

theorem shift_injective (a : F) : Function.Injective (shift a) := by
  intro s t h
  simpa [shift, d] using congrFun (congrFun h d) 1

theorem kernel_form (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y)
    (he : f e = e) (hs : σ f = 1) : f = shift a (f d 1) := by
  funext x i
  fin_cases i
  · simpa [shift, hs] using first ha hf he x
  · simpa [shift, hs] using middle ha hf he x
  · exact third hf he x

theorem kernel_iff (ha : a ≠ 0) (f : V → V) :
    ((∀ x y, B a (f x) (f y) = B a x y) ∧ f e = e ∧ σ f = 1) ↔
      ∃! t : F, f = shift a t := by
  constructor
  · rintro ⟨hf, he, hs⟩
    have h := kernel_form ha hf he hs
    exact ⟨_, h, fun _ ht => shift_injective a (ht.symm.trans h)⟩
  · rintro ⟨t, rfl, _⟩
    exact ⟨shift_preserves a t, shift_fixes a t, σ_shift a t⟩

theorem shift_comp (a t u : F) : shift a t ∘ shift a u = shift a (t + u) := by
  funext x i
  fin_cases i <;> simp [shift]
  · linear_combination a * t * u * x 2 * two_half
  · ring

theorem shift_zero (a : F) : shift a 0 = id := by
  funext x i
  fin_cases i <;> simp [shift]

theorem shift_iterate (a t : F) (n : ℕ) : (shift a t)^[n] = shift a ((n : F) * t) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih => rw [Function.iterate_succ, ih, shift_comp, Nat.cast_succ, add_mul, one_mul]

theorem iterate_five (ha : a ≠ 0) (hf : ∀ x y, B a (f x) (f y) = B a x y)
    (he : f e = e) (hs : σ f = 1) : f^[5] = id := by
  rw [kernel_form ha hf he hs, shift_iterate, ZMod.natCast_self, zero_mul, shift_zero]

end PairLab.Witt
