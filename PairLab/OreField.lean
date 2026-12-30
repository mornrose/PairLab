module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
Left fractions for a left Noetherian domain. Right multiplication by a
fixed element is left-linear, even when the coefficients do not commute.
The Noetherian hypothesis rules out a left-linear embedding R × R → R.
-/
namespace PairLab.OreField
open scoped nonZeroDivisors

section
variable {R : Type*} [Ring R] [IsDomain R] [IsNoetherian R R]

/-- For a nonzero denominator b, solve x a = y b with x nonzero.
The hypothesis also allows a = 0. -/
theorem left_multiple (a b : R) (hb : b ≠ 0) :
    ∃ x y : R, x ≠ 0 ∧ x * a = y * b := by
  let f : R × R →ₗ[R] R := {
    toFun p := p.1 * a - p.2 * b
    map_add' := by
      intro p q
      simp only [Prod.fst_add, Prod.snd_add, add_mul]
      abel
    map_smul' := by
      intro r p
      change r * p.1 * a - r * p.2 * b = r * (p.1 * a - p.2 * b)
      rw [mul_assoc, mul_assoc, mul_sub] }
  have hn : ¬ Function.Injective f :=
    fun h => not_subsingleton R (IsNoetherian.subsingleton_of_injective h)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨p, q, he, hne⟩ := hn
  have hz : f (p - q) = 0 := by rw [map_sub, he, sub_self]
  have h : (p - q).1 * a = (p - q).2 * b := sub_eq_zero.mp hz
  refine ⟨(p - q).1, (p - q).2, ?_, h⟩
  intro hx
  rw [hx, zero_mul] at h
  have hy : (p - q).2 = 0 := (mul_eq_zero.mp h.symm).resolve_right hb
  exact hne (sub_eq_zero.mp (Prod.ext hx hy))

end

theorem left_ore (R : Type*) [Ring R] [IsDomain R] [IsNoetherian R R] :
    Nonempty (OreLocalization.OreSet R⁰) := by
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro a b
  obtain ⟨x, y, hx, he⟩ := left_multiple a (b : R) (nonZeroDivisors.coe_ne_zero b)
  exact ⟨y, ⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩, he⟩

/-- The canonical numerator map embeds the original ring in the division
ring obtained by inverting its nonzero elements on the left. -/
theorem embed (R : Type) [Ring R] [IsDomain R] [IsNoetherian R R] :
    ∃ (D : Type) (_ : DivisionRing D) (e : R →+* D), Function.Injective e := by
  obtain ⟨ore⟩ := left_ore R
  exact ⟨OreLocalization R⁰ R, inferInstance, OreLocalization.numeratorRingHom,
    OreLocalization.numeratorHom_inj (S := R⁰) inf_le_left⟩

end PairLab.OreField
