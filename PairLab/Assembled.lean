module
public import PairLab.PairSeed
public import PairLab.Bridge
public import PairLab.Certificate
@[expose] public section

/-! Connect finite-index interpolation to the occupancy and frame polynomials. -/
namespace PairLab.Assembled
open MvPolynomial Orientation
noncomputable section
open scoped Classical

variable {G X B I : Type} [Group G] [AddCommGroup X] [DistribMulAction G X]
    [Fintype B] [Fintype I] {D : B → Set X} {p : I → G} {v : I → X → ℝ}

structure Ready (D : B → Set X) (p : I → G) (v : I → X → ℝ) (n h : ℕ)
    {W : Type} (o : Degree.Orientation X X W) : Prop where
  valid : o.Valid h (n/h)
  cover : ∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball
  start : ∀ z, h ≠ 2 → (∀ j ∈ o.ball, eval z (o.pair j) = o.base j) →
    eval z (o.poly o.pair) = 1
  correct : ∀ i, eval (v i) (o.poly o.pair) = (selected D (p i) : ℝ)
  common : ∀ i, eval (v i) o.normGap = 0
  reference : ∀ i, Agree D (p i) 1 → ∀ j, eval (v i) (o.pair j) = o.base j

variable {H L K : Type} [Group H] [Fintype K] [DivisionRing L]
    [FaithfulSMul G X] {ι : H →* G} {u w : X} {h : ℕ}

theorem orientation (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (tag : G → K) (onto : Function.Surjective tag) (index : Fintype.card K ≤ 48)
    (eqtag : ∀ g k, tag g = tag k ↔ ∃ t : H, ι t * g = k)
    (free : ∀ t : H, ∀ n : ℕ, 0 < n → (ι t)^n = 1 → t = 1)
    (pos : 0 < h) (even : Even h) (low : h = 2 → Low G D) (order : Nat.card (Sym G D) = h)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hf : ∀ a, (shell G D a).Finite)
    (stab : (stabilizer G u w).Finite) (pool : Readings.CommonCell D p v) :
    ∃ (W : Type) (o : Degree.Orientation X X W), Ready D p v (Fintype.card K) h o := by

  by_cases htwo : h = 2
  · subst htwo
    have h2 : ∀ t : H, ι t * ι t = 1 → t = 1 :=
      fun t ht => free t 2 (by decide) (by rwa [sq])
    obtain ⟨o,valid,words,_,_,ok,sphere,ref⟩ :=
      Bridge.low_orientation e he tag onto index eqtag h2 (low rfl) order hit hf stab pool
    exact ⟨_,o,valid,words,fun _ h => (h rfl).elim,ok,sphere,ref⟩
  obtain ⟨q,_,hq,_,eq,_⟩ := Readings.realize D p u w v pool
  have disjoint := PairSeed.disjoint_of_no_torsion (order.trans_ne pos.ne') free
  have h4 : 4 ≤ h := by obtain ⟨k,hk⟩ := even; omega
  obtain ⟨j,hj,hj'⟩ := hit
  obtain ⟨o,valid,pq,ref,words,_,_,ok,start⟩ :=
    PairSeed.index_synthesis e he tag onto eqtag disjoint h4 order index
      ⟨⟨j,hj⟩,j,hj'⟩ (hf u) (hf w) stab p q hq
  obtain ⟨T,hs,hT⟩ := Bridge.complete_ball hf p o.ball
  let a := {o with ball := T}
  refine ⟨_,a,valid,fun b hb j he => hs (words b hb j he), ?_,?_,?_,?_⟩
  · exact fun z _ hz => start z (fun j hj => hz j (hs hj))
  · exact fun i => ok i (v i) fun j _ => eq i j
  · intro i
    simp only [a, Degree.Orientation.normGap, map_add, map_sum, map_pow, eval_C, pq, eq,
      ref, hT, add_neg_cancel]
  · intro i hi j
    have hh : Orientation.read D j (p i) = pair D j := by simpa [Orientation.read] using hi j
    change eval (v i) (o.pair j) = o.base j
    rw [pq,eq,ref,hh]

/-- The selector conditions left after the orientation construction.
The shape and capacity hypotheses of Certificate.Observations are tested
later for each competitor, without changing the coefficients. -/
structure Inputs (X : Type) (h : ℕ) where
  P : Degree.Poly X
  table : Finset (X → ℝ)
  compactSet : Set (X → ℝ)
  compact : IsCompact compactSet
  small : P.totalDegree ≤ Degree.selectorCost h
  nonneg : ∀ v ∈ table, 0 ≤ eval v P
  m : ℕ
  g : ℕ
  mpos : 0 < m
  gpos : 0 < g
  ε : ℝ
  εpos : 0 < ε

variable {W : Type} {n : ℕ} {o : Degree.Orientation X X W}

def plan (r : Ready D p v n h o) (b : Inputs X h) : Certificate.Scheme X X W where
  o := o
  h := h
  P := b.P
  S := b.table
  K := b.compactSet
  compact := b.compact
  covered := r.cover
  nonneg := b.nonneg
  seed v _ := r.start v
  m := b.m
  g := b.g
  m_pos := b.mpos
  g_pos := b.gpos
  ε := b.ε
  ε_pos := b.εpos

omit [FaithfulSMul G X] [Fintype I] in
theorem calibrated105 (r : Ready D p v n h o) (b : Inputs X h)
    (hp : 0 < h) (he : Even h) (hi : n ≤ 48) :
    ∃ c : Certificate.Coeff, Certificate.Calibrated (plan r b) c ∧
      ∀ (a : ℝ) (A : Degree.Poly X), A.totalDegree ≤ 1 →
        5 + (Degree.frame o h ⟨a,c.M,c.b,c.l,c.c,Certificate.reward (plan r b)⟩ A b.P).totalDegree ≤ 105 := by
  obtain ⟨c,hc⟩ := Certificate.calibrate (plan r b)
  exact ⟨c, hc, Certificate.price_degree (plan r b) n hp he hi r.valid b.small c⟩

omit [FaithfulSMul G X] [Fintype I] in
theorem Ready.inner_zero (r : Ready D p v n h o) (i : I)
    (active : eval (v i) (o.poly o.pair) ≠ 0) : eval (v i) o.innerGap = 0 := by
  have ha : Agree D (p i) 1 := by
    by_contra hn
    exact active (by rw [r.correct,selected,ite_eq_right hn,Rat.cast_zero])
  have hs := Penalty.sphere_identity o (v i)
  simp only [r.common, r.reference i ha, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero] at hs
  linarith

omit [FaithfulSMul G X] [Fintype I] in
theorem Ready.test (r : Ready D p v n h o) (b : Inputs X h) (i : I)
    (active : eval (v i) (o.poly o.pair) ≠ 0) (selectedRoot : eval (v i) b.P = 0) :
    Certificate.accepts (plan r b) (v i) :=
  ⟨r.common i, r.inner_zero i active, selectedRoot⟩

end
end PairLab.Assembled
