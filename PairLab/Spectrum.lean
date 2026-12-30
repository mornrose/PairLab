module
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace PairLab.Spectrum
open scoped Classical ComplexConjugate
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G]

abbrev Dual (G : Type) [AddCommGroup G] := AddChar G ℂ

def hat (f : G → ℂ) (u : Dual G) : ℂ := ∑ x, f x * u x
def inv (F : Dual G → ℂ) (x : G) : ℂ := ∑ u, F u * u (-x)
def fourier (f : G → ℚ) := hat (fun x => (f x : ℂ))

theorem invert (f : G → ℂ) (x : G) :
    inv (hat f) x = (Fintype.card G : ℂ) * f x := by
  simp only [inv,hat,Finset.sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, add_neg_eq_zero, mul_ite, mul_zero]
  simp [mul_comm]

theorem recover (F : Dual G → ℂ) (u : Dual G) :
    hat (inv F) u = (Fintype.card G : ℂ) * F u := by
  have eq (v : Dual G) (x : G) : F v * v (-x) * u x = F v * (u-v) x := by
    rw [AddChar.sub_apply]; ring
  simp only [hat,inv,Finset.sum_mul,eq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, AddChar.sum_eq_ite, sub_eq_zero, mul_ite,mul_zero]
  simp [mul_comm]

theorem inv_injective : Function.Injective (inv (G := G)) := by
  intro F H eq
  funext u
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [← recover, ← recover, eq]

theorem negative (f : G → ℚ) (u : Dual G) : fourier f (-u) = conj (fourier f u) := by
  simp only [fourier,hat,map_sum,map_mul,map_ratCast, AddChar.neg_apply,
    AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

def conv (F : Dual G → ℂ) (b : Dual G) : ℂ := ∑ u, F u * F (b-u)

theorem square (F : Dual G → ℂ) (x : G) :
    inv (conv F) x = inv F x ^ 2 := by
  simp only [inv,conv,Finset.sum_mul,sq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  symm
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro v
  simp only [Equiv.coe_addRight, add_sub_cancel_right,AddChar.add_apply]
  ring

def Spin (f : G → ℚ) : Prop := ∀ x, f x ^ 2 = 1

structure Matches (f g : G → ℚ) : Prop where
  pair : ∀ u, fourier f u * fourier f (-u) = fourier g u * fourier g (-u)
  quad : ∀ u v w s, u + v = w + s →
    fourier f u * fourier f v * (fourier f (-w) * fourier f (-s)) =
    fourier g u * fourier g v * (fourier g (-w) * fourier g (-s))

theorem conv_zero {f : G → ℚ} (hf : Spin f) {b : Dual G} (hb : b ≠ 0) :
    conv (fourier f) b = 0 := by
  have he : inv (conv (fourier f)) = fun _ : G => (Fintype.card G : ℂ)^2 := by
    funext x
    rw [square, fourier, invert, mul_pow, ← Rat.cast_pow, hf, Rat.cast_one, mul_one]
  have h := recover (conv (fourier f)) b
  rw [he,hat,← Finset.mul_sum,AddChar.sum_eq_ite,ite_eq_right hb,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

variable {f g : G → ℚ}

def ratio (f g : G → ℚ) (u : Dual G) : ℂ := fourier g u / fourier f u

theorem neg_ne {u : Dual G} (h : fourier f u ≠ 0) : fourier f (-u) ≠ 0 := by
  rw [negative]
  exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h

namespace Matches
variable (h : Matches f g)
include h

theorem support (u : Dual G) : fourier f u ≠ 0 ↔ fourier g u ≠ 0 := by
  have hp := h.pair u
  constructor
  · intro hn hz
    rw [hz,zero_mul] at hp
    exact mul_ne_zero hn (neg_ne hn) hp
  · intro hn hz
    rw [hz,zero_mul] at hp
    exact mul_ne_zero hn (neg_ne hn) hp.symm

theorem ratio_ne {u : Dual G} (hu : fourier f u ≠ 0) : ratio f g u ≠ 0 :=
  div_ne_zero ((h.support u).mp hu) hu

theorem pair_ratio {u : Dual G} (hu : fourier f u ≠ 0) :
    ratio f g u * ratio f g (-u) = 1 := by
  rw [ratio,ratio,div_mul_div_comm,← h.pair,div_self (mul_ne_zero hu (neg_ne hu))]

theorem freiman {u v w s : Dual G} (hsum : u + v = w + s)
    (hu : fourier f u ≠ 0) (hv : fourier f v ≠ 0)
    (hw : fourier f w ≠ 0) (hs : fourier f s ≠ 0) :
    ratio f g u * ratio f g v = ratio f g w * ratio f g s := by
  have he : ratio f g u * ratio f g v * (ratio f g (-w) * ratio f g (-s)) = 1 := by
    unfold ratio
    rw [div_mul_div_comm, div_mul_div_comm (fourier g (-w)), div_mul_div_comm,
      ← h.quad u v w s hsum, div_self (mul_ne_zero (mul_ne_zero hu hv)
        (mul_ne_zero (neg_ne hw) (neg_ne hs)))]
  apply mul_right_cancel₀ (mul_ne_zero (h.ratio_ne (neg_ne hw)) (h.ratio_ne (neg_ne hs)))
  rw [he, mul_mul_mul_comm, h.pair_ratio hw, h.pair_ratio hs, one_mul]
end Matches

end
end PairLab.Spectrum
