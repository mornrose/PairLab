module

public import PairLab.Template
public import PairLab.Slots
public import PairLab.Capacity

@[expose] public section

/-!
Transfer retained placements near a common beneficiary to one true
target patch. Only the finite list of inspected offsets needs a local
two-sided comparison. No information about the competing configuration
away from those tests is used.
-/

namespace PairLab.Shadow
open Geometry FrameWindow FrameMatrix Template MvPolynomial
open scoped Classical Matrix
noncomputable section

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same tolerance works at every ordered frame with vertices in A.
No assumption about the shape of A or the spacing of its points is needed. -/
theorem uniform (F : Frame E) (b : Module.Basis (Fin 3) ℝ E)
    (A Q : Finset E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Frame E, (∀ i, u i ∈ A) →
      (∀ i, dist (v i) (u i) < δ) → defect F v < δ →
      defect F u = 0 ∧ ∀ z ∈ Q, dist (T b v z) (T b u z) < ε := by
  have one (u : Frame E) : ∃ d : ℝ, 0 < d ∧ ∀ v : Frame E,
      dist v u < d → defect F v < d →
      defect F u = 0 ∧ ∀ z ∈ Q, dist (T b v z) (T b u z) < ε := by
    let good := {v : Frame E | ∀ z ∈ Q, dist (T b v z) (T b u z) < ε}
    have op : IsOpen good := by
      simp only [good, Set.ofPred_forall]
      exact isOpen_biInter_finset fun z _ =>
        isOpen_lt ((T_smooth b z).continuous.dist continuous_const) continuous_const
    have mem : u ∈ good := fun _ _ => (dist_self _).trans_lt he
    obtain ⟨d, hd, ball⟩ := Metric.isOpen_iff.mp op u mem
    by_cases zero : defect F u = 0
    · exact ⟨d, hd, fun v hv _ => ⟨zero, ball (Metric.mem_ball.mpr hv)⟩⟩
    have pos := lt_of_le_of_ne (defect_nonneg F u) (Ne.symm zero)
    have openBad : IsOpen {v | defect F u / 2 < defect F v} :=
      isOpen_lt continuous_const (defect_smooth F).continuous
    obtain ⟨r, hr, bad⟩ := Metric.isOpen_iff.mp openBad u (by
      change defect F u / 2 < defect F u; linarith)
    refine ⟨min r (defect F u / 2), lt_min hr (by linarith), ?_⟩
    intro v hv tiny
    have large : defect F u / 2 < defect F v :=
      bad (Metric.mem_ball.mpr (hv.trans_le (min_le_left ..)))
    exact (large.not_ge (tiny.trans_le (min_le_right ..)).le).elim
  choose d pos works using one
  have finite : {u : Frame E | ∀ i, u i ∈ A}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin 5 => (↑A : Set E)) (fun _ => A.finite_toSet)
  let values := insert 1 (d '' {u : Frame E | ∀ i, u i ∈ A})
  obtain ⟨δ, hδ, low⟩ := Set.exists_min_image values id ((finite.image d).insert 1)
    ⟨1, Set.mem_insert ..⟩
  have hp : 0 < δ := by
    rcases hδ with rfl | ⟨u, _, rfl⟩
    · exact one_pos
    · exact pos _
  refine ⟨δ, hp, ?_⟩
  intro u v hu hv tiny
  have le : δ ≤ d u := low _ (Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩)
  exact works u v (((dist_pi_lt_iff hp).mpr hv).trans_le le) (tiny.trans_le le)

variable {L : Module.Basis (Fin 3) ℝ E} {a : B → Space} {i : B}
    (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)

def predict (u : Frame E) (z : Space) := T p.basis u (L.equivFun.symm z)

def Aligned (D : Finset Space) (u v : Frame E) : Prop :=
  ∀ z ∈ D, dist (predict s p v z) (predict s p u z) < p.ε / 3

theorem tolerance (A : Finset E) (D : Finset Space) {η : ℝ} (sep : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ η ∧ δ ≤ (p.width/2)^2 ∧
    ∀ u v : Frame E, (∀ k, u k ∈ A) → (∀ k, dist (v k) (u k) < δ) →
      defect (template L s.u s.t) v < δ →
      defect (template L s.u s.t) u = 0 ∧ Aligned s p D u v := by
  obtain ⟨d, hd, h⟩ := uniform (template L s.u s.t) p.basis A (D.image L.equivFun.symm)
    (div_pos p.positive (by norm_num : (0 : ℝ) < 3))
  let δ := min d (min (η/2) ((p.width/2)^2))
  have hp : 0 < δ := lt_min hd (lt_min (half_pos sep) (sq_pos_of_pos (half_pos p.width_pos)))
  have le : δ ≤ d := min_le_left ..
  have limits : δ ≤ η/2 ∧ δ ≤ (p.width/2)^2 := le_min_iff.mp (min_le_right _ _)
  refine ⟨δ, hp, by linarith [limits.1], limits.2, ?_⟩
  intro u v hu hv err
  obtain ⟨zero, near⟩ := h u v hu (fun k => (hv k).trans_le le) (err.trans_le le)
  exact ⟨zero, fun z hz => near _ (Finset.mem_image_of_mem _ hz)⟩

variable {P : Type}

/-- Two-sided proximity only on the open radius-2ε test balls.
The true point and the candidate point need not share a cell label. -/
def LocalComparison (D : Finset Space) (v : Frame E) (point : P → E) : Prop :=
  ∀ z ∈ D,
    (∀ j, dist (point j) (predict s p v z) < 2*p.ε →
      ∃ y ∈ physical L a, dist y (point j) < p.ε/3) ∧
    (∀ y ∈ physical L a, dist y (predict s p v z) < 2*p.ε →
      ∃ j, dist (point j) y < p.ε/3)

variable {s p} {D : Finset Space} {u v : Frame E} {point : P → E}

theorem exact_active (hz : defect (template L s.u s.t) u = 0) :
    p.active p.width u :=
  ⟨p.width_pos, le_rfl, ne_of_eq_of_ne
    (gate_one _ _ p.width_pos (hz.trans_le (sq_nonneg _))) one_ne_zero⟩

/-- A common beneficiary close to a true target point fixes the actual
target slot. The strict margins leave space for both displacement errors. -/
theorem slot_exact (hu : ∀ k, u k ∈ physical L a)
    (hz : defect (template L s.u s.t) u = 0) (near : Aligned s p D u v)
    (sub : D ⊆ p.Q) {z : Space} (mem : z ∈ D)
    {y x : E} (hy : y ∈ physical L a) (approx : dist y x < p.ε/3)
    (slot : dist x (predict s p v z) < 2*p.ε) : y = predict s p u z := by
  by_contra bad
  have far : 3*p.ε ≤ dist y (predict s p u z) :=
    p.missed_distance (exact_active hz) hu hy ⟨z, sub mem⟩ bad
  linarith [near z mem, dist_triangle y x (predict s p v z),
    dist_triangle y (predict s p v z) (predict s p u z), p.positive]

variable [Fintype P]

theorem reading (hu : ∀ k, u k ∈ physical L a)
    (hz : defect (template L s.u s.t) u = 0) (near : Aligned s p D u v)
    (sub : D ⊆ p.Q) (ok : (p.scene v point).Spaced)
    (locality : LocalComparison s p D v point) {z : Space} (mem : z ∈ D) :
    Periodic.raw (p.scene v point) z =
      if predict s p u z ∈ physical L a then 1 else 0 := by
  let j : p.Q := ⟨z, sub mem⟩
  rw [show Periodic.raw (p.scene v point) z = (p.scene v point).occupancy j from
    Periodic.on_query _ j]
  split
  next present =>
    have close : dist (predict s p u z) (predict s p v z) < 2*p.ε := by
      rw [dist_comm]
      linarith [near z mem, p.positive]
    obtain ⟨k, hk⟩ := (locality z mem).2 _ present close
    have small : dist (point k) (predict s p v z) ≤ p.ε := by
      have step := dist_triangle (point k) (predict s p u z) (predict s p v z)
      rw [dist_comm (predict s p u z)] at step
      linarith [near z mem, p.positive]
    have flat := FlatWindows.Scene.flat ok (p := k) (z := j) small
    exact (FlatWindows.Scene.occupancy_eq ok (ne_of_eq_of_ne flat one_ne_zero)).trans flat
  next absent =>
    apply Finset.sum_eq_zero
    intro k _
    by_contra hit
    have hk : dist (point k) (predict s p v z) < 2*p.ε :=
      FlatWindows.Scene.support ok (p := k) (z := j) hit
    obtain ⟨y, hy, eq⟩ := (locality z mem).1 k hk
    exact absent (slot_exact hu hz near sub mem hy eq hk ▸ hy)

/-! ## Identifying the exact frame and its orientation query -/

variable (s p)

structure Located (u : Frame E) (j : s.Index) : Prop where
  root : RealData.q (L.equivFun (u 0)) = RealData.q (s.root j)
  vertices : ∀ i, u i = u 0 + j.val.1 (template L s.u s.t i)
  prediction : ∀ z, T p.basis u z = u 0 + j.val.1 z

theorem locate (hu : ∀ k, u k ∈ physical L a) (hz : defect (template L s.u s.t) u = 0) :
    ∃ j, Located s p u j := by
  obtain ⟨g, _, verts, pred⟩ := exact_direction L a p.based hu hz
  have fit : FifthPoint.Fits (CommonRead.points a) s.frame (matrix L g) (L.equivFun (u 0)) := by
    intro z hm
    obtain ⟨k, rfl⟩ := (template_range L s.u s.t z).mp hm
    rw [matrix_apply, LinearEquiv.symm_apply_apply, ← map_add, ← verts]
    exact hu k
  obtain ⟨j, ⟨dir, pos⟩, _⟩ := s.exhaustive g _ fit
  rw [s.direction_inv] at dir
  subst g
  exact ⟨j, pos.symm, verts, pred⟩

def reference (j : s.Index) : Space → ℝ :=
  letI := s.coordinateAction
  CommonRead.view a s.direction s.root j

variable {s p} {j : s.Index}

theorem Located.true_read (loc : Located s p u j) (z : Space) :
    (if predict s p u z ∈ physical L a then (1 : ℝ) else 0) = reference s j z := by
  let inst := s.coordinateAction
  have eq : seen L a j.val.1 (L.equivFun (u 0)) = seen L a j.val.1 (s.root j) := by
    obtain ⟨k, hk⟩ := (RealData.q_eq _ _).mp loc.root
    rw [hk, seen_periodic]
  unfold reference
  rw [predict, loc.prediction, ← Template.view_indicator, ← eq]
  simp only [Template.seen_iff]

theorem filter_eq (hu : ∀ k, u k ∈ physical L a) (hz : defect (template L s.u s.t) u = 0)
    (loc : Located s p u j) (near : Aligned s p D u v) (sub : D ⊆ p.Q)
    (ok : (p.scene v point).Spaced) (locality : LocalComparison s p D v point)
    {q : Degree.Poly Space} (used : WindowInputs.used q ⊆ D) :
    eval (Periodic.raw (p.scene v point)) q = eval (reference s j) q :=
  WindowInputs.eval_agree q fun z hz' =>
    (reading hu hz near sub ok locality (used hz')).trans (loc.true_read z)

variable [Fintype B]

def Kept (s : FiveSystem.Setup L a i) (j : s.Index) : Prop :=
  letI := s.coordinateAction
  Orientation.Agree (Periodic.D a) (s.direction j) 1

def Selects (s : FiveSystem.Setup L a i) (q : Degree.Poly Space) : Prop :=
  ∀ j, eval (reference s j) q ≠ 0 → Kept s j

theorem selects_prepared (s : FiveSystem.Setup L a i) {W : Type}
    {o : Degree.Orientation Space Space W} {n h : ℕ} :
    letI := s.coordinateAction
    Periodic.Prepared a s.direction s.root n h o → Selects s (o.poly o.pair) := by
  let inst := s.coordinateAction
  intro ready j ne
  have val : eval (reference s j) (o.poly o.pair) =
      (Orientation.selected (Periodic.D a) (s.direction j) : ℝ) := ready.correct (.inl j)
  by_contra hn
  change ¬ Orientation.Agree (Periodic.D a) (s.direction j) 1 at hn
  exact ne (by rw [val, Orientation.selected, ite_eq_right hn, Rat.cast_zero])

private theorem anchors_inj {z w : Space} (hz : z ∈ Periodic.anchors a)
    (hw : w ∈ Periodic.anchors a) (eq : RealData.q z = RealData.q w) : z = w := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hw
  rw [PairStabilizer.lift_eq, PairStabilizer.lift_eq] at eq
  exact congrArg _ (Subtype.ext eq : k = l)

/-- An exact placement modulo periods and the common beneficiary determine
the slot and the absolute frame, including its root. -/
theorem same_placement (full : PairStabilizer.Full (RealData.b a))
    (kept : Kept s j) (lu : Located s p u j) (lv : Located s p v j)
    {z w : Space} (hz : z ∈ Periodic.anchors a) (hw : w ∈ Periodic.anchors a)
    (common : predict s p u z = predict s p v w) : z = w ∧ u = v := by
  let inst := s.coordinateAction
  let d : PairStabilizer.J s.group RealData.q (RealData.b a) := ⟨s.direction j, kept⟩
  have moved (y : Space) : d⁻¹.val • y = L.equivFun (j.val.1 (L.equivFun.symm y)) := by
    change (s.direction j)⁻¹ • y = _
    rw [s.periodicSystem.mat, s.matrix_eq, matrix_apply]
  rw [predict, predict, lu.prediction, lv.prediction] at common
  have eq := congrArg (fun x => RealData.q (L.equivFun x)) common
  simp only [map_add, lu.root, lv.root] at eq
  have zw : z = w := by
    apply anchors_inj hz hw
    apply (PairStabilizer.quotient_eq full d⁻¹ z w).mp
    rw [moved, moved]
    exact add_left_cancel eq
  subst w
  have root : u 0 = v 0 := add_right_cancel common
  refine ⟨rfl, ?_⟩
  funext k
  exact (lu.vertices k).trans ((congrArg (· + j.val.1 (template L s.u s.t k)) root).trans
    (lv.vertices k).symm)

/-- A single local transfer: a retained candidate, its observed slot and
its actual beneficiary are sent to an exact retained placement and slot.
The candidate spacing and the narrow gate imply the required window
separation without an extra Boolean-readout assumption. -/
theorem transfer {q : Degree.Poly Space} (select : Selects s q)
    (sub : D ⊆ p.Q) (used : WindowInputs.used q ⊆ D)
    (hu : ∀ k, u k ∈ physical L a) (hz : defect (template L s.u s.t) u = 0)
    (near : Aligned s p D u v) (narrow : defect (template L s.u s.t) v ≤ (p.width/2)^2)
    (apart : ∀ x y, x ≠ y → 4*p.ε ≤ dist (point x) (point y))
    (locality : LocalComparison s p D v point)
    (retained : eval (Periodic.raw (p.scene v point)) q ≠ 0)
    {z : Space} (mem : z ∈ D) {y x : E} (hy : y ∈ physical L a)
    (approx : dist y x < p.ε/3) (slot : dist x (predict s p v z) < 2*p.ε) :
    ∃ j, Located s p u j ∧ Kept s j ∧ y = predict s p u z := by
  have active : p.active p.width v :=
    ⟨p.width_pos, le_rfl, ne_of_eq_of_ne (gate_one _ _ p.width_pos narrow) one_ne_zero⟩
  have ok : (p.scene v point).Spaced :=
    indexed_spaced L (p.close active) p.positive p.radius_pos.le p.collar p.inset p.labels apart
  obtain ⟨j, loc⟩ := locate s p hu hz
  rw [filter_eq hu hz loc near sub ok locality used] at retained
  exact ⟨j, loc, select j retained, slot_exact hu hz near sub mem hy approx slot⟩

variable (s p)

/-- A uniform bound for *all* finite lists of recentered candidate frames.
Only the vertices must be close to the finite true list A. The two-sided
comparison is restricted to the test balls in D, which can be much smaller
than the full radius-R neighbourhood. The index type counts incidences,
not just period classes of frames. -/
theorem uniform_capacity (full : PairStabilizer.Full (RealData.b a))
    (A : Finset E) (target : ∀ x ∈ A, x ∈ physical L a)
    (D : Finset Space) (sub : D ⊆ p.Q) (anchors : Periodic.anchors a ⊆ D)
    (q : Degree.Poly Space) (used : WindowInputs.used q ⊆ D)
    (select : Selects s q) {η : ℝ} (pos : 0 < η) :
    letI := s.coordinateAction
    letI := s.enumeration
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Type) [Fintype I] (v : I → Frame E)
      (P : I → Type) [∀ k, Fintype (P k)] (point : ∀ k, P k → E)
      (z : I → Space) (x y : E),
      y ∈ physical L a → dist y x < p.ε/3 →
      Capacity.Separated η v →
      (∀ k i, ∃ w ∈ A, dist (v k i) w < δ) →
      (∀ k, defect (template L s.u s.t) (v k) < δ) →
      (∀ k j l, j ≠ l → 4*p.ε ≤ dist (point k j) (point k l)) →
      (∀ k, LocalComparison s p D (v k) (point k)) →
      (∀ k, eval (Periodic.raw (p.scene (v k) (point k))) q ≠ 0) →
      (∀ k, z k ∈ Periodic.anchors a) →
      (∀ k, dist x (predict s p (v k) (z k)) < 2*p.ε) →
      Fintype.card I ≤ Periodic.retainedCount a s.direction := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  obtain ⟨δ, hd, hη, hw, close⟩ := tolerance s p A D pos
  refine ⟨δ, hd, ?_⟩
  intro I finI v P finP point z x y hy approx sep vertices small apart localH keep tags serve
  choose u mem near using vertices
  have each (k : I) : ∃ j, Located s p (u k) j ∧ Kept s j ∧
      y = predict s p (u k) (z k) := by
    obtain ⟨zero, align⟩ := close (u k) (v k) (mem k) (near k) (small k)
    exact transfer select sub used (fun l => target _ (mem k l)) zero align
      ((small k).le.trans hw) (apart k) (localH k) (keep k) (anchors (tags k)) hy approx (serve k)
  choose index loc accepted fixed using each
  have inj : Function.Injective index := by
    intro k l e
    have hl : Located s p (u l) (index k) := e.symm ▸ loc l
    have eq := (same_placement full (accepted k) (loc k) hl (tags k) (tags l)
      ((fixed k).symm.trans (fixed l))).2
    by_contra ne
    have kv : dist (v k) (u k) < δ := (dist_pi_lt_iff hd).mpr (near k)
    have lv : dist (v l) (u k) < δ := by
      rw [eq]
      exact (dist_pi_lt_iff hd).mpr (near l)
    linarith [sep k l ne, dist_triangle_right (v k) (v l) (u k)]
  unfold Periodic.retainedCount
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn index
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, accepted k⟩) inj.injOn

/-! ## A single two-sided comparison near the first frame -/

/-- The inspected list D is fixed before the large geometric ball is
chosen. No term in this bound involves the size of the completed table. -/
def scale (s : FiveSystem.Setup L a i) (D : Finset Space) : ℝ :=
  (∑ k, ‖template L s.u s.t k‖) + ∑ z ∈ D, radius L z

omit [Fintype B] in
theorem radius_control (D : Finset Space) (sub : D ⊆ p.Q) (active : p.active p.width v)
    {x r : E} (bound : dist x r ≤ scale s D) {w : Space} (hw : w ∈ D)
    (slot : dist x (predict s p v w) < 2*p.ε) :
    (∀ k, dist (v k) r ≤ 3*scale s D + 6*p.ε) ∧
    ∀ z ∈ D, dist (predict s p v z) r + 2*p.ε ≤ 3*scale s D + 6*p.ε := by
  have nf (k : Fin 5) : 0 ≤ ‖template L s.u s.t k‖ := norm_nonneg _
  have nq (z : Space) : 0 ≤ radius L z := norm_nonneg _
  have fv (k : Fin 5) : ‖template L s.u s.t k‖ ≤ scale s D :=
    (Finset.single_le_sum (f := fun i => ‖template L s.u s.t i‖) (fun j _ => nf j)
      (Finset.mem_univ k)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => nq _))
  have lab (z : Space) (hz : z ∈ D) : radius L z ≤ scale s D :=
    (Finset.single_le_sum (f := radius L) (fun j _ => nq j) hz).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => nf _))
  obtain ⟨g, verts, pred⟩ := (p.close active).placement
  have length (a b : E) : dist (a+b) a = ‖b‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have reaches (z : Space) (hz : z ∈ D) :
      dist (predict s p v z) (v 0) ≤ scale s D + p.ε := by
    have he := dist_triangle (predict s p v z) (v 0 + g (L.equivFun.symm z)) (v 0)
    rw [length, g.norm_map] at he
    have hn : dist (predict s p v z) (v 0 + g (L.equivFun.symm z)) < p.ε :=
      pred _ (Finset.mem_image_of_mem _ (sub hz))
    have hl : ‖L.equivFun.symm z‖ ≤ scale s D := lab z hz
    linarith
  have root : dist (v 0) r ≤ 2*scale s D + 3*p.ε := by
    rw [dist_comm]
    linarith [dist_triangle_left r (predict s p v w) x,
      dist_triangle r (predict s p v w) (v 0), reaches w hw]
  constructor
  · intro k
    have he := dist_triangle (v k) (v 0 + g (template L s.u s.t k)) (v 0)
    rw [length, g.norm_map] at he
    linarith [verts k, fv k, dist_triangle (v k) (v 0) r, p.positive]
  · intro z hz
    linarith [dist_triangle (predict s p v z) (v 0) r, reaches z hz]

/-- Two-sided local matching of sets. Only the point being queried
is required to lie in the ball, not its nearby counterpart. -/
def Patch (X : Set E) (r : E) (R δ : ℝ) (point : P → E) : Prop :=
  (∀ k, dist (point k) r ≤ R → ∃ y ∈ X, dist y (point k) < δ) ∧
  ∀ y ∈ X, dist y r ≤ R → ∃ k, dist (point k) y < δ

omit [Fintype P] in
/-- All required target shadows, including the common beneficiary, now
come from one bounded target neighbourhood. No matching of points or
frames is needed outside this ball. -/
theorem ball_capacity (full : PairStabilizer.Full (RealData.b a))
    (D : Finset Space) (sub : D ⊆ p.Q) (anchors : Periodic.anchors a ⊆ D)
    (q : Degree.Poly Space) (used : WindowInputs.used q ⊆ D) (select : Selects s q)
    {η : ℝ} (pos : 0 < η) (r : E) (hr : r ∈ physical L a) :
    letI := s.coordinateAction
    letI := s.enumeration
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Type) [Fintype I] (v : I → Frame E)
      (P : Type) [Fintype P] (point : P → E) (z : I → Space) (b : P),
      dist (point b) r ≤ scale s D →
      Patch (physical L a) r (3*scale s D + 6*p.ε) δ point →
      Capacity.Separated η v →
      (∀ k j, ∃ l, point l = v k j) →
      (∀ k, defect (template L s.u s.t) (v k) < δ) →
      (∀ j l, j ≠ l → 4*p.ε ≤ dist (point j) (point l)) →
      (∀ k, eval (Periodic.raw (p.scene (v k) point)) q ≠ 0) →
      (∀ k, z k ∈ Periodic.anchors a) →
      (∀ k, dist (point b) (predict s p (v k) (z k)) < 2*p.ε) →
      Fintype.card I ≤ Periodic.retainedCount a s.direction := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  let R := 3*scale s D + 6*p.ε
  obtain ⟨A, hA⟩ := Template.enumerate hr (R+1)
  obtain ⟨d, hd, count⟩ := uniform_capacity s p full A (fun x hx => ((hA x).mp hx).1)
    D sub anchors q used select pos
  let δ := min (min d 1) (min (p.ε/3) ((p.width/2)^2))
  have hp : 0 < δ := lt_min (lt_min hd one_pos)
    (lt_min (div_pos p.positive (by norm_num)) (sq_pos_of_pos (half_pos p.width_pos)))
  have dl : δ ≤ d ∧ δ ≤ 1 := le_min_iff.mp (min_le_left ..)
  have dr : δ ≤ p.ε/3 ∧ δ ≤ (p.width/2)^2 := le_min_iff.mp (min_le_right ..)
  refine ⟨δ, hp, ?_⟩
  intro I finI v P finP point z b bound patch sep vert err apart keep tags serve
  have inside : dist (point b) r ≤ R := by
    unfold R
    linarith [p.positive, dist_nonneg (x := point b) (y := r)]
  obtain ⟨y, hy, approx⟩ := patch.1 b inside
  have range (k : I) := radius_control s p D sub
    (v := v k) ⟨p.width_pos, le_rfl,
      ne_of_eq_of_ne (gate_one _ _ p.width_pos ((err k).le.trans dr.2)) one_ne_zero⟩
    bound (anchors (tags k)) (serve k)
  refine count I v (fun _ => P) (fun _ => point) z (point b) y hy (approx.trans_le dr.1)
    sep ?_ (fun k => (err k).trans_le dl.1) (fun _ => apart) ?_ keep tags serve
  · intro k j
    obtain ⟨l, he⟩ := vert k j
    have hl : dist (point l) r ≤ R := he.symm ▸ (range k).1 j
    obtain ⟨w, hw, near⟩ := patch.1 l hl
    refine ⟨w, (hA _).mpr ⟨hw, ?_⟩, ?_⟩
    · linarith [dist_triangle w (point l) r, dl.2]
    · rw [← he, dist_comm]
      exact near.trans_le dl.1
  · intro k z hz
    have le := (range k).2 z hz
    constructor
    · intro j close
      obtain ⟨w, hw, near⟩ := patch.1 j
        (by linarith [dist_triangle (point j) (predict s p (v k) z) r])
      exact ⟨w, hw, near.trans_le dr.1⟩
    · intro w hw close
      obtain ⟨l, near⟩ := patch.2 w hw (by linarith [dist_triangle w (predict s p (v k) z) r])
      exact ⟨l, near.trans_le dr.1⟩

end
end PairLab.Shadow
