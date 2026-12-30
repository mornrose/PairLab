module
public import PairLab.PhysicalLaw
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

/-! Choose all orientation queries first, and only then the inspection ball.
The new selector has no variables outside that ball. -/
namespace PairLab.ClosedWindow
open Degree Periodic Certificate WindowInputs MvPolynomial Geometry Assembled RealData
open LocalModel PairStabilizer
open scoped Classical
noncomputable section

variable {U : Type}
def trim (Q : Finset U) (p : Poly U) :=
  substReads (fun i => if i ∈ Q then X i else 0) p

theorem trim_degree (Q : Finset U) (p : Poly U) :
    (trim Q p).totalDegree ≤ p.totalDegree := by
  refine (subst_le _ _ 1 ?_).trans (by simp)
  intro i
  split <;> simp

theorem eval_trim (Q : Finset U) (p : Poly U) (v : U → ℝ) :
    eval v (trim Q p) = eval (mask Q v) p := by
  rw [trim,eval_subst]
  have h : (fun j => eval v (if j ∈ Q then X j else 0)) = mask Q v := by
    funext j
    unfold mask
    split <;> simp
  rw [h]

theorem trim_vars (Q : Finset U) (p : Poly U) : (trim Q p).vars ⊆ Q := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [trim,substReads]
  | add p q hp hq =>
    rw [show trim Q (p+q) = trim Q p + trim Q q by simp [trim,substReads]]
    exact (vars_add_subset ..).trans (Finset.union_subset hp hq)
  | mul_X p i hp =>
    rw [show trim Q (p*X i) = trim Q p * (if i ∈ Q then X i else 0) by simp [trim,substReads]]
    refine (vars_mul ..).trans (Finset.union_subset hp ?_)
    split
    · next hi => simpa
    · simp

theorem trim_used (Q : Finset U) (p : Poly U) : used (trim Q p) ⊆ Q := by
  intro i hi
  exact trim_vars Q p ((mem_vars_iff_mem_support i).mpr (Finset.mem_biUnion.mp hi))

theorem anchor_hit {B : Type} [Fintype B] (a : B → Space) (z : differences (b a)) :
    lift (liftable a) z ∈ anchors a :=
  Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

local instance (priority := high) : DecidableEq Space := fun a b => Classical.propDecidable (a=b)

variable {W : Type} {o : Degree.Orientation Space Space W} {h : ℕ} {Q : Finset Space}

def start {B : Type} (a : B → Space) [Fintype B] (o : Degree.Orientation Space Space W) (h : ℕ) :=
  queries (anchors a) o h 0

theorem finish {B : Type} [Fintype B] {a : B → Space}
    (cover : start a o h ⊆ Q) (p : Poly Space) :
    queries Q o h (trim Q p) ⊆ Q := by
  intro i hi
  rcases Finset.mem_union.mp hi with hq | hu
  · exact hq
  obtain ⟨u,hs,hj⟩ := Finset.mem_biUnion.mp hu
  rcases Finset.mem_union.mp hs with hs | hs
  · rcases Finset.mem_insert.mp hs with he | he
    · subst u
      exact trim_used Q p hj
    · exact cover (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u,Finset.mem_union_left _ (Finset.mem_insert_of_mem he),hj⟩))
  · exact cover (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨u,Finset.mem_union_right _ hs,hj⟩))

variable {B I G E : Type} [Fintype B] [Group G] [DistribMulAction G Space]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : B → Space} {p : I → G} {x : I → Space} {n : ℕ}

theorem start_anchors (sub : start a o h ⊆ Q) : anchors a ⊆ Q :=
  fun _ hi => sub (Finset.mem_union_left _ hi)

theorem start_A (sub : start a o h ⊆ Q) : used (o.poly o.pair) ⊆ Q :=
  fun _ hi => sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨o.poly o.pair,by simp [signals],hi⟩))

theorem exact_mask (v : Space → ℝ) (hv : Rooted.Boolean v) :
    Rooted.Boolean (mask Q v) := by
  intro i
  unfold mask
  split
  · exact hv i
  · exact Or.inl rfl

theorem local_view (v : Space → ℝ) :
    View G q (b a) a Q (mask Q v) ↔ View G q (b a) a Q v := by
  unfold View
  refine exists_congr fun _ => exists_congr fun _ => forall_congr' fun i =>
    forall_congr' fun hi => ?_
  rw [mask,ite_eq_left hi]

theorem selector (sp : Spatial G q E) (full : Full (b a))
    (r : Prepared a p x n (order G a) o) (i : B) (sub : start a o (order G a) ⊆ Q) :
    ∃ P : Poly Space, P.totalDegree ≤ selectorCost (order G a) ∧
      queries Q o (order G a) P ⊆ Q ∧
      (∀ v, Rooted.Boolean v → 0 ≤ eval v P ∧ (eval v P = 0 ↔ View G q (b a) a Q v)) ∧
      (∀ v, Rooted.Boolean v → eval v P = 0 → eval v (o.poly o.pair) = 1) := by
  let hl := liftable a
  obtain ⟨P,degree,ok⟩ := LocalModel.select sp full a (fun _ => rfl) i (layout hl i Q)
  have eq : LocalModel.extend hl Q = Q := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact start_anchors sub (anchor_hit a z)
    · exact Finset.subset_union_left
  have test (v : Space → ℝ) (hv : Rooted.Boolean v) :
      0 ≤ eval v (trim Q P) ∧ (eval v (trim Q P) = 0 ↔ View G q (b a) a Q v) := by
    rw [eval_trim, ← local_view v]
    obtain ⟨nn,iff⟩ := ok (mask Q v) (exact_mask v hv)
    refine ⟨nn, iff.trans ⟨fun he => ?_,fun he => ?_⟩⟩
    · have ht := to_view hl i Q a he.1 he.2
      rwa [eq] at ht
    · have ht : View G q (b a) a (LocalModel.extend hl Q) (mask Q v) := by rw [eq]; exact he
      exact from_view hl i Q a (fun _ => rfl) (exact_mask v hv) ht
  refine ⟨trim Q P,(trim_degree Q P).trans degree,finish sub _,test,?_⟩
  intro v hv hz
  exact retained a full r Q (fun _ _ he => eval_agree _ fun j hj => he j (start_A sub hj))
    v hv ((test v hv).2.mp hz)

theorem place_table [Fintype I] (sp : Spatial G q E) (full : Full (b a))
    (roots : ∀ j, x j ∈ CommonRead.points a)
    (r : Prepared a p x n (order G a) o) (i : B)
    (sub : start a o (order G a) ⊆ Q)
    (hp : ∃ j, p j = 1) (ε : ℝ) (he : 0 < ε) :
    ∃ inp : Inputs Space (order G a), inp.g = retainedCount a p ∧
      inp.ε = ε ∧ inp.table = table Q ∧ inp.compactSet = cube Q ∧
      queries ∅ o (order G a) inp.P ⊆ Q ∧
      SelectedTable a p x Q n o r inp ∧
      (∀ v, Rooted.Boolean v → (eval v inp.P = 0 ↔ View G q (b a) a Q v)) := by
  obtain ⟨P,deg,cov,tst,active⟩ := selector sp full r i sub
  let inp := inputs (h := order G a) Q P deg (fun v hv => (tst v hv).1)
    (Fintype.card B) (retainedCount a p) (Fintype.card_pos_iff.mpr ⟨i⟩)
    (retained_pos a hp) ε he
  have cov' : queries ∅ o (order G a) inp.P ⊆ Q := by
    unfold queries WindowInputs.complete
    exact (Finset.union_subset_union (Finset.empty_subset _) (Finset.Subset.refl _)).trans cov
  refine ⟨inp,rfl,rfl,rfl,rfl,cov',?_,fun v hv => (tst v hv).2⟩
  refine ⟨rfl,⟨Q,Finset.Subset.refl _,tst,active,Q,cov,rfl,rfl⟩,?_,?_⟩
  · exact fun v hv ha => active v (table_bits (Q:=Q) hv).1 ha.2.2
  · intro j hj
    exact (tst _ (boolean a p x j)).2.mpr (on_target a full p x roots j hj Q)

end
end PairLab.ClosedWindow
