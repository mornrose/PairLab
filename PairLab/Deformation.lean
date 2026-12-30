module

public import PairLab.Spectrum
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace PairLab.Spectrum
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℚ}

def twist (f g : G → ℚ) (k : ℕ) (u : Dual G) : ℂ :=
  fourier f u * ratio f g u ^ k

namespace Matches
variable (h : Matches f g)
include h

theorem convolution (hf : Spin f) (k : ℕ) :
    conv (twist f g k) = conv (fourier f) := by
  funext b
  by_cases hb : b = 0
  · subst b
    unfold conv
    apply Finset.sum_congr rfl
    intro u _
    rw [zero_sub,twist,twist, mul_mul_mul_comm,← mul_pow]
    by_cases hu : fourier f u = 0
    · simp [hu]
    rw [h.pair_ratio hu,one_pow,mul_one]
  by_cases hex : ∃ w, fourier f w ≠ 0 ∧ fourier f (b-w) ≠ 0
  · obtain ⟨w,hw,hbw⟩ := hex
    suffices conv (twist f g k) b =
        conv (fourier f) b * (ratio f g w * ratio f g (b-w)) ^ k by
      rw [this,conv_zero hf hb,zero_mul]
    unfold conv
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [twist,twist,mul_mul_mul_comm,← mul_pow]
    by_cases hu : fourier f u = 0
    · simp [hu]
    by_cases hv : fourier f (b-u) = 0
    · simp [hv]
    rw [h.freiman (by simp : u + (b-u) = w + (b-w)) hu hv hw hbw]
  · unfold conv
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : fourier f u = 0
    · simp [twist,hu]
    have hv : fourier f (b-u) = 0 := not_ne_iff.mp (fun h' => hex ⟨u,hu,h'⟩)
    simp [twist,hv]

theorem inverse_square (hf : Spin f) (k : ℕ) (x : G) :
    inv (twist f g k) x ^ 2 = (Fintype.card G : ℂ) ^ 2 := by
  rw [← square,h.convolution hf,square,fourier,invert,mul_pow,← Rat.cast_pow,hf,Rat.cast_one,
    mul_one]

theorem finite_ratio (hf : Spin f) {u : Dual G} (hu : fourier f u ≠ 0) :
    IsOfFinOrder (ratio f g u) := by
  let code : ℕ → G → Bool := fun k x => decide (inv (twist f g k) x = (Fintype.card G : ℂ))
  obtain ⟨i,j,hij,hc⟩ := Finite.exists_ne_map_eq_of_infinite code
  have he : twist f g i = twist f g j := by
    apply inv_injective
    funext x
    have e : inv (twist f g i) x = (Fintype.card G : ℂ) ↔
        inv (twist f g j) x = (Fintype.card G : ℂ) := by
      simpa only [code,decide_eq_decide] using congrFun hc x
    by_cases hi : inv (twist f g i) x = (Fintype.card G : ℂ)
    · exact hi.trans (e.mp hi).symm
    · exact ((sq_eq_sq_iff_eq_or_eq_neg.mp (h.inverse_square hf i x)).resolve_left hi).trans
        ((sq_eq_sq_iff_eq_or_eq_neg.mp (h.inverse_square hf j x)).resolve_left
          (mt e.mpr hi)).symm
  have hp : ratio f g u ^ i = ratio f g u ^ j := mul_left_cancel₀ hu (congrFun he u)
  have get {a b : ℕ} (lt : a < b) (eq : ratio f g u ^ a = ratio f g u ^ b) :
      IsOfFinOrder (ratio f g u) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨b-a, Nat.sub_pos_of_lt lt, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero a (h.ratio_ne hu))
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one,eq]
  rcases lt_or_gt_of_ne hij with hi | hj
  · exact get hi hp
  · exact get hj hp.symm
end Matches

end
end PairLab.Spectrum
