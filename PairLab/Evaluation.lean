module

public import PairLab.Certificate
public import PairLab.Degree

@[expose] public section

/-!
At a fixed frame, occupancy readings and geometric error are separate
functions of the available particle labels. Only the occupancy vector is
tested for membership in the finite table. The error may vary continuously
even when every occupancy is zero or one.
-/

namespace PairLab.Evaluation
open MvPolynomial Degree Certificate
open scoped Classical
noncomputable section

/-- All data here are fixed as the set of available particles varies.
The geometry sum can include an outer shell beyond the occupancy windows. -/
structure Frame (P I : Type) where
  vertices : Finset P
  five : vertices.card = 5
  gate : ℝ
  vicinity : Finset P
  window : I → P → ℝ
  region : Finset P
  fixed : ℝ
  error : P → ℝ

namespace Frame

variable {P I J B : Type} (f : Frame P I) (s : Scheme I J B) (w : Coeff)

def readings (S : Finset P) (j : I) : ℝ :=
  ∑ i ∈ f.vicinity with i ∈ S, f.window j i

def geometry (S : Finset P) : ℝ :=
  f.fixed + ∑ i ∈ f.region with i ∈ S, f.error i

def charge (S : Finset P) : ℝ :=
  price s w f.gate (C (f.geometry S)) (f.readings S)

def value (S : Finset P) : ℝ :=
  if f.vertices ⊆ S then f.charge s w S else 0

/-- Substitute occupancy variables first. The independent geometry term
is affine in the particle labels and carries the same gate and multiplier. -/
def poly : Poly P :=
  substReads (fun j => readout f.vicinity (f.window j))
    (Degree.frame s.o s.h ⟨f.gate, w.M, w.b, w.l, w.c, reward s⟩ 0 s.P) +
  C (f.gate * w.M) * (C f.fixed + readout f.region f.error)

theorem eval_poly (S : Finset P) :
    eval (available S) (f.poly s w) = f.charge s w S := by
  simp only [poly, charge, price, geometry, map_add, map_mul, eval_C,
    eval_subst, eval_readout, Penalty.frame_eval, map_zero]
  unfold readings
  ring

theorem framed_eq_value : framed f.vertices (f.poly s w) = f.value s w := by
  funext S
  simp only [framed, value, eval_poly]

/-- A certificate may present the error using any polynomial with the
correct numerical value. Its formal degree plays no role in this equality. -/
theorem agrees {F U : Type} (O : Observations s F U) (a : F) (S : Finset P)
    (gate : O.gate a = f.gate) (read : O.v a = f.readings S)
    (geo : eval (O.v a) (O.G a) = f.geometry S) :
    (localCell s O w).cost a = eval (available S) (f.poly s w) := by
  rw [eval_poly]
  change price s w _ _ _ = _
  unfold charge price
  rw [Penalty.frame_eval, Penalty.frame_eval, eval_C, geo, gate, read]

/-- The classification furnished by the same calibrated coefficients,
now directly for the single particle-label polynomial. -/
theorem classify (hw : Calibrated s w) (S : Finset P) (gate : 0 < f.gate)
    (bounded : f.readings S ∈ s.K) (geo : 0 ≤ f.geometry S)
    (disc : f.geometry S < s.ε → f.readings S ∈ s.S)
    (keep : f.geometry S < s.ε → accepts s (f.readings S) → A s (f.readings S) = 1) :
    (f.geometry S < s.ε ∧ accepts s (f.readings S) ∧
      eval (available S) (f.poly s w) = f.gate * (w.M * f.geometry S - reward s)) ∨
    0 < eval (available S) (f.poly s w) ∨
    (A s (f.readings S) = 0 ∧ f.geometry S = 0 ∧ eval (available S) (f.poly s w) = 0) := by
  rw [eval_poly]
  simpa only [charge, eval_C] using
    hw.classify _ bounded (C (f.geometry S)) (by simpa using geo)
      (by simpa using disc) (by simpa using keep) _ gate

variable {D : ℕ}

theorem degree (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h) :
    (f.poly s w).totalDegree ≤ degreeLimit s.h (D / s.h) := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (subst_readouts_le _ _ _).trans (frame_degree s.o ho _ 0 s.P (by simp) hp)
  · exact ((scale_le _ _).trans (geometry_le ..)).trans
      ((by decide : 1 ≤ 8).trans (le_max_left _ _))

theorem order (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h) :
    f.vertices.card + (f.poly s w).totalDegree ≤ 105 := by
  rw [f.five]
  exact (Nat.add_le_add_left (f.degree s w ho hp) 5).trans (index_limit hh he hi)

theorem body (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h) :
    BodyLE 105 (f.value s w) := by
  rw [← framed_eq_value]
  exact degree_to_body _ _ (f.order s w hh he hi ho hp)

/-- Only supports containing the five frame labels occur. The coefficient
on each support is fixed before choosing the occupied subset. -/
theorem expansion (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h) :
    ∃ c : Finset P → ℝ, ∀ S, f.value s w S =
      ∑ T ∈ S.powerset with f.vertices ⊆ T ∧ T.card ≤ 105, c T := by
  let p := f.poly s w
  refine ⟨fun T => ∑ d ∈ p.support with f.vertices ∪ d.support = T, p.coeff d, ?_⟩
  intro S
  rw [← f.framed_eq_value, Degree.framed_eq, Finset.sum_fiberwise_eq_sum_filter p.support _
    (fun d => f.vertices ∪ d.support) (fun d => p.coeff d), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have le := (monomial_card f.vertices p hd).trans (f.order s w hh he hi ho hp)
  simp only [Finset.mem_filter, Finset.mem_powerset, le, Finset.subset_union_left, and_true, p]

theorem two_to_105 (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h) :
    ∃ c : Finset P → ℝ, ∀ S, f.value s w S =
      ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T := by
  obtain ⟨c, hc⟩ := f.expansion s w hh he hi ho hp
  refine ⟨fun T => if f.vertices ⊆ T then c T else 0, ?_⟩
  intro S
  rw [hc, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp only [Finset.mem_filter]
  have ge : f.vertices ⊆ T → 2 ≤ T.card := by
    intro h
    have := Finset.card_le_card h
    rw [f.five] at this
    omega
  tauto

end Frame

variable {P I J B F U : Type} {D : ℕ} (s : Scheme I J B) (w : Coeff)

/-- The accounting model may use a different particle type U for orbit
representatives. The availability set S indexes actual particle images. -/
theorem ledger_eval [Fintype F] [Fintype U] (O : Observations s F U)
    (data : F → Frame P I) (S : Finset P)
    (present : ∀ a, (data a).vertices ⊆ S)
    (gate : ∀ a, O.gate a = (data a).gate)
    (read : ∀ a, O.v a = (data a).readings S)
    (geo : ∀ a, eval (O.v a) (O.G a) = (data a).geometry S) :
    (localCell s O w).energy = (Fintype.card U : ℝ) + ∑ a, (data a).value s w S := by
  unfold Ledger.Cell.energy
  apply congrArg ((Fintype.card U : ℝ) + ·)
  apply Finset.sum_congr rfl
  intro a _
  rw [(data a).agrees s w O a S (gate a) (read a) (geo a), Frame.eval_poly,
    Frame.value, ite_eq_left (present a)]

/-- The same fixed coefficients work on every subset, including with the
degree-104 crowding term. The per-particle baseline is kept separate. -/
theorem assembled (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h)
    (frames : Finset F) (data : F → Frame P I)
    (roots : Finset P) (neighbours : P → Finset P) (θ : P → P → ℝ) (pressure : ℝ) :
    ∃ c : Finset P → ℝ, ∀ S, (∑ a ∈ frames, (data a).value s w S) +
      pressure * (∑ i ∈ roots, crowd i (neighbours i) (θ i) S) =
      ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T := by
  choose costs hc using fun a => (data a).two_to_105 s w hh he hi ho hp
  -- Specializing the existing assembly to no frames leaves just crowding.
  let empty : Empty → FrameData P I J B s.h D := fun e => nomatch e
  obtain ⟨repel, hr⟩ := Degree.two_to_105 hh he hi ∅ empty roots neighbours θ pressure
  simp only [Finset.sum_empty, zero_add] at hr
  refine ⟨fun T => (∑ a ∈ frames, costs a T) + repel T, ?_⟩
  intro S
  simp only [hc, hr, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := frames)]

end
end PairLab.Evaluation
