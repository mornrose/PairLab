module
public import PairLab.EnergyLaw
@[expose] public section

namespace PairLab.EnergyLaw
open SmoothAssembly Certificate MvPolynomial
open scoped Classical ContDiff
noncomputable section

variable {E I J B P Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem eval_smooth (v : Y → I → ℝ) (h : ∀ i, ContDiff ℝ ∞ (fun y => v y i))
    (p : Degree.Poly I) : ContDiff ℝ ∞ (fun y => eval (v y) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (h i)

namespace Law
variable (D : Law E I J B)

structure Regular : Prop where
  gate : ContDiff ℝ ∞ D.gate
  fixed : ContDiff ℝ ∞ D.fixed
  weight : ∀ i, ContDiff ℝ ∞ (fun z : Frame E × E => D.weight z.1 z.2 i)
  error : ContDiff ℝ ∞ (fun z : Frame E × E => D.error z.1 z.2)
  near : ContDiff ℝ ∞ (fun z : E × E => D.near z.1 z.2)

theorem cost_smooth (h : D.Regular) (u : Y → Frame E) (v : Y → I → ℝ) (g : Y → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ∀ i, ContDiff ℝ ∞ (fun y => v y i)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => D.cost (u y) (v y) (g y)) := by
  simp only [cost,price,Penalty.frame_eval,eval_C,Penalty.Signals.rest,Penalty.Signals.aligned,
    Penalty.Signals.last]
  have ev := eval_smooth v hv
  refine (h.gate.comp hu).mul ((contDiff_const.mul hg).add ?_)
  refine (contDiff_const.mul ((ev _).pow 2)).add ?_
  refine (contDiff_const.mul (((ev _).pow 2).mul (ev _))).add ?_
  exact (contDiff_const.mul (((ev _).mul (ev _)).mul (ev _))).add
    (contDiff_const.mul ((ev _).pow 2))

theorem total_smooth (h : D.Regular) : D.family.Smooth := by
  intro P _
  change ContDiff ℝ ∞ (D.value P)
  unfold value
  have coord (i : P) : ContDiff ℝ ∞ (fun x : P → E => x i) := contDiff_apply ℝ _ i
  refine ContDiff.add (ContDiff.sum fun a _ => ?_) (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
  · have ha : ContDiff ℝ ∞ (fun x : P → E => x ∘ a) :=
      contDiff_pi.mpr fun i => coord (a i)
    unfold localPrice
    refine D.cost_smooth h _ _ _ ha (fun j => ContDiff.sum fun i _ => ?_)
      ((h.fixed.comp ha).add (ContDiff.sum fun i _ => ?_))
    · exact (h.weight j).comp (ha.prodMk (coord i))
    · exact h.error.comp (ha.prodMk (coord i))
  · unfold localCrowd
    refine (ContDiff.sum fun j _ => ?_).pow 104
    by_cases e : j = i
    · simp only [ite_eq_left e]; exact contDiff_const
    · simp only [ite_eq_right e]; exact h.near.comp ((coord i).prodMk (coord j))

end Law

end
end PairLab.EnergyLaw
