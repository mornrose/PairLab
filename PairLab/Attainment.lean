module

public import PairLab.Slots

@[expose] public section

namespace PairLab.Periodic
open Geometry Orientation WindowInputs Assembled Certificate MvPolynomial
open scoped Classical
noncomputable section
local instance (priority := high) : DecidableEq Space := fun a b => Classical.propDecidable (a=b)
variable {B I G W : Type} [Fintype B] [Group G] [DistribMulAction G Space]
    {a : B → Space} {p : I → G} {x : I → Space} {n : ℕ}
    {o : Degree.Orientation Space Space W} {V : Finset Space}
    {r : Prepared a p x n (order G a) o} {inp : Inputs Space (order G a)}

/-- Exact ordered target frames, evaluated with the actual finite queries.
There is no capacity or slot assumption in the evaluation at the reference. -/
theorem target_cost (st : SelectedTable a p x V n o r inp)
    {Q : Finset Space} (cover : queries ∅ o (order G a) inp.P ⊆ Q)
    (w : Coeff) (i : I) :
    price (plan r inp) w 1 (C 0) (mask Q (listView a p x (.inl i))) =
      if Agree (D a) (p i) 1 then -reward (plan r inp) else 0 := by
  let j : Extra a G I := .inl i
  let v := listView a p x j
  change eval (mask Q v) (Degree.frame o (order G a)
    ⟨1,w.M,w.b,w.l,w.c,reward (plan r inp)⟩ (C 0) inp.P) = _
  have hf : eval v (o.poly o.pair) = (selected (D a) (p i) : ℝ) := r.correct j
  have hn : eval v o.normGap = 0 := r.common j
  obtain ⟨hp,ha,_,hn',hj,_⟩ := masked_values cover v
  rw [Penalty.frame_eval]
  simp only [Penalty.Signals.rest,Penalty.Signals.aligned,Penalty.Signals.last,
    Penalty.fromOrientation,hp,ha,hn',hj,hn,eval_C]
  split
  · next h =>
    have active : eval v (o.poly o.pair) = 1 := by rw [hf,selected,ite_eq_left h,Rat.cast_one]
    have halign : eval v o.innerGap = 0 := r.inner_zero j (active.trans_ne one_ne_zero)
    have hP : eval v inp.P = 0 := st.reference j h
    rw [halign,hP,active]
    ring
  · next h =>
    rw [hf,selected,ite_eq_right h,Rat.cast_zero]
    ring

theorem target_sum [Fintype I] (st : SelectedTable a p x V n o r inp)
    (count : inp.g = retainedCount a p)
    {Q : Finset Space} (cover : queries ∅ o (order G a) inp.P ⊆ Q)
    (w : Coeff) :
    (Fintype.card B : ℝ) +
      (∑ i : I, price (plan r inp) w 1 (C 0) (mask Q (listView a p x (.inl i)))) = 0 := by
  simp_rw [target_cost st cover w]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (Fintype.card B : ℝ) + (retainedCount a p : ℝ) * -((inp.m : ℝ) / inp.g) = 0
  have nz : (inp.g : ℝ) ≠ 0 := (Nat.cast_pos.mpr inp.gpos).ne'
  rw [← count,st.size,mul_neg,mul_div_cancel₀ _ nz, add_neg_cancel]

theorem inspection (st : SelectedTable a p x V n o r inp) :
    ∃ Q : Finset Space, V ⊆ Q ∧ queries ∅ o (order G a) inp.P ⊆ Q ∧
      inp.table = table Q ∧ inp.compactSet = cube Q := by
  obtain ⟨F,hF,_,_,Q,hQ,eq,hc⟩ := st.patch
  refine ⟨Q,hF.trans (Finset.subset_union_left.trans hQ),?_,eq,hc⟩
  unfold queries complete at hQ ⊢
  exact (Finset.union_subset_union (Finset.empty_subset _) (Finset.Subset.refl _)).trans hQ

end
end PairLab.Periodic
