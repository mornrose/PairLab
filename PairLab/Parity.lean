module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Four signs with prescribed product. False means +1 and true means -1.
The sum is not divided by eight, so all the equalities are exact over ℚ.
-/
namespace PairLab

def bit (d x y z : Bool) : Bool := xor d (xor x (xor y z))

/-- Each of the four factors sees its own sign, while the first three signs
    are averaged independently and the last is fixed by the parity. -/
def mix (A B C D : Bool → ℚ) (d : Bool) : ℚ :=
  ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
    A x * B y * C z * D (bit d x y z)

def difference (A : Bool → ℚ) := A false - A true

/-- A factored formula for the entire discrepancy, even at and above the threshold. -/
theorem mix_difference (A B C D : Bool → ℚ) :
    mix A B C D false - mix A B C D true =
    difference A * difference B * difference C * difference D := by
  simp only [mix, Fintype.sum_bool, bit, difference]
  change
    (A true * B true * C true * D true + A true * B true * C false * D false +
      (A true * B false * C true * D false + A true * B false * C false * D true) +
      (A false * B true * C true * D false + A false * B true * C false * D true +
        (A false * B false * C true * D true + A false * B false * C false * D false))) -
    (A true * B true * C true * D false + A true * B true * C false * D true +
      (A true * B false * C true * D true + A true * B false * C false * D false) +
      (A false * B true * C true * D true + A false * B true * C false * D false +
        (A false * B false * C true * D false + A false * B false * C false * D true))) = _
  ring

theorem mix_invisible (A B C D : Bool → ℚ)
    (h : A false = A true ∨ B false = B true ∨ C false = C true ∨ D false = D true) :
    mix A B C D false = mix A B C D true := by
  apply sub_eq_zero.mp
  rw [mix_difference]
  rcases h with h | h | h | h <;> simp [difference, h]

/-- The threshold is additive, with no assumptions on values at higher orders. -/
theorem four_costs {a b c d u v w t : ℕ} {A B C D : Bool → ℚ}
    (ha : a < u → A false = A true) (hb : b < v → B false = B true)
    (hc : c < w → C false = C true) (hd : d < t → D false = D true)
    (budget : a+b+c+d < u+v+w+t) :
    mix A B C D false = mix A B C D true := by
  apply mix_invisible
  by_cases e₁ : a < u
  · exact Or.inl (ha e₁)
  by_cases e₂ : b < v
  · exact Or.inr (Or.inl (hb e₂))
  by_cases e₃ : c < w
  · exact Or.inr (Or.inr (Or.inl (hc e₃)))
  exact Or.inr (Or.inr (Or.inr (hd (by omega))))

/-- Individual hits repeated at the same site are allowed. -/
def labelMoment {m : ℕ} (hits : List (Bool × Fin m))
    (read : Bool → Fin m → ℚ) (move : Fin m → Fin m → Fin m)
    (s : Bool) : ℚ :=
  ∑ y : Fin m, (hits.map fun h => read (xor s h.1) (move y h.2)).prod

end PairLab
