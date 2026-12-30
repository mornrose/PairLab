module

public import PairLab.Detection
public import PairLab.Shadow

@[expose] public section

/-!
One good frame sets common coordinates for all incidences at a beneficiary.
Only its checked ball is compared with the true periodic target. Other
frames may have different inspection balls and particle enumerations.
-/
namespace PairLab.ApproxPatch
open Geometry FrameWindow FrameMatrix Template RealData Shadow MvPolynomial
open scoped Classical Matrix
noncomputable section

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Module.Basis (Fin 3) ℝ E} {a : B → Space} {i : B} {C : Set E}
    (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)

def root (L : Module.Basis (Fin 3) ℝ E) (a : B → Space) (j : B) := L.equivFun.symm (a j)

theorem root_mem (j : B) : root L a j ∈ physical L a := by
  change L.equivFun (L.equivFun.symm (a j)) ∈ CommonRead.points a
  rw [LinearEquiv.apply_symm_apply, point_iff]
  exact ⟨j, rfl⟩

def move (g : Iso E) (t y : E) := t + g y

theorem move_dist (g : Iso E) (t y z : E) : dist (move g t y) (move g t z) = dist y z := by
  rw [move, move, dist_add_left, g.isometry.dist_eq]

theorem predict_move (g : Iso E) (t : E) (v : Frame E) (z : Space) :
    predict s p (place g t v) z = move g t (predict s p v z) :=
  T_covariant _ _ _ _ _

variable (loc : Detection.FiniteBalls C) (u : Frame E)

abbrev Pool := Detection.pool loc (u 0) p.outer

def GoodView [Fintype B] : Prop :=
  letI := s.coordinateAction
  LocalModel.View s.group q (b a) a p.Q (Detection.read p loc u)

variable {s p loc u} {r τ : ℝ}

theorem root_dist {g : Iso E} {t x : E} (eq : move g t (u 0) = x) (y : E) :
    dist (move g t y) x = dist y (u 0) := by rw [← eq, move_dist]

theorem view_coordinates [Fintype B] (full : PairStabilizer.Full (b a))
    (view : GoodView s p loc u) :
    ∃ (j : B) (k : Iso E),
      (∀ z ∈ p.Q, Detection.read p loc u z = 1 ↔
        Detection.pos L k (root L a j) z ∈ physical L a) ∧
      ∀ z, Detection.pos L k (root L a j) z ∈ physical L a →
        radius L z ≤ p.R → z ∈ p.Q := by
  let _ := s.coordinateAction
  obtain ⟨g, j, matchAt⟩ := view
  let k := (g.val.val)⁻¹
  have he (z : Space) : Detection.pos L k (root L a j) z ∈ physical L a ↔
      Overlap.model a ((g,j) : Overlap.Pose s.group a) z = true := by
    rw [Overlap.model_iff a full]
    have act : g.val⁻¹ • z = matrix L k *ᵥ z := rfl
    change L.equivFun (L.equivFun.symm (a j) + k (L.equivFun.symm z)) ∈ CommonRead.points a ↔
      g.val⁻¹ • z + a j ∈ CommonRead.points a
    rw [act, matrix_apply, map_add, LinearEquiv.apply_symm_apply, add_comm]
  refine ⟨j, k, ?_, ?_⟩
  · intro z hz
    rw [he, Overlap.model, decide_eq_true_eq]
    exact matchAt _ hz
  · intro z hz le
    apply Detection.contains p z _ le
    by_contra off
    exact Bool.false_ne_true ((Overlap.model_outside a (g,j) off).symm.trans ((he z).mp hz))

theorem close_hit (ok : (Detection.scene p loc u).Spaced)
    (small : (Detection.scene p loc u).penalty < FlatWindows.threshold p.ε)
    (tiny : (Detection.scene p loc u).penalty < τ^4) (pos : 0 < τ)
    {x : Pool s p loc u} {z : p.Q} (hit : (Detection.scene p loc u).weight x z ≠ 0) :
    dist x.val (predict s p u z.val) < τ := by
  have flat := (FlatWindows.Scene.hit_flat ok small hit).2
  have bound := ((FlatWindows.Scene.parts_le ok).2.2 x z).trans_lt tiny
  rw [FlatWindows.Scene.defect, flat, one_mul] at bound
  exact lt_of_not_ge fun h => bound.not_ge (pow_le_pow_left₀ pos.le h 4)

theorem defect_lt (ok : (Detection.scene p loc u).Spaced)
    (tiny : (Detection.scene p loc u).penalty < τ^2) (pos : 0 < τ) :
    defect (template L s.u s.t) u < τ := by
  have bound : defect (template L s.u s.t) u ^ 2 < τ^2 :=
    (FlatWindows.Scene.parts_le ok).1.trans_lt tiny
  exact lt_of_not_ge fun h => bound.not_ge (pow_le_pow_left₀ pos.le h 2)

theorem to_label (ok : (Detection.scene p loc u).Spaced)
    (small : (Detection.scene p loc u).penalty < FlatWindows.threshold p.ε)
    (tiny : (Detection.scene p loc u).penalty < τ^4) (pos : 0 < τ)
    (x : Pool s p loc u) (inside : dist x.val (u 0) ≤ p.R) :
    ∃ z ∈ p.Q, Detection.read p loc u z = 1 ∧ dist x.val (predict s p u z) < τ := by
  obtain ⟨z, ⟨_, one⟩, _⟩ := FlatWindows.Scene.unique_plateau ok small (p := x) inside
  have nz := ne_of_eq_of_ne one one_ne_zero
  refine ⟨z.val, z.property, ?_, close_hit ok small tiny pos nz⟩
  rw [Detection.read, Periodic.on_query _ z]
  exact (FlatWindows.Scene.occupancy_eq ok nz).trans one

theorem from_label (ok : (Detection.scene p loc u).Spaced)
    (small : (Detection.scene p loc u).penalty < FlatWindows.threshold p.ε)
    (tiny : (Detection.scene p loc u).penalty < τ^4) (pos : 0 < τ)
    {z : Space} (mem : z ∈ p.Q) (one : Detection.read p loc u z = 1) :
    ∃ x : Pool s p loc u, dist x.val (predict s p u z) < τ := by
  let l : p.Q := ⟨z,mem⟩
  have he : (Detection.scene p loc u).occupancy l = 1 :=
    (Periodic.on_query (Detection.scene p loc u) l).symm.trans one
  obtain ⟨x, hx, _⟩ := (FlatWindows.Scene.occupied_iff ok small l).mp he
  have hit := FlatWindows.Scene.flat ok (p := x) (z := l) hx.le
  exact ⟨x, close_hit ok small tiny pos (x := x) (z := l) (hit.trans_ne one_ne_zero)⟩

def Tight (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)
    (loc : Detection.FiniteBalls C) (u : Frame E) (τ : ℝ) : Prop :=
  (Detection.scene p loc u).Spaced ∧
  (Detection.scene p loc u).penalty < FlatWindows.threshold p.ε ∧
  (Detection.scene p loc u).penalty < τ^4 ∧
  Close p.basis (template L s.u s.t) (p.Q.image L.equivFun.symm) τ u

/-- The threshold does not depend on the configuration, its local
particle count, or the placement of the frame. -/
theorem threshold (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)
    (pos : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Set E} (loc : Detection.FiniteBalls C),
      Detection.Apart C p.ε → ∀ {r : ℝ} {u : Frame E}, p.active r u →
      (Detection.scene p loc u).penalty < δ → Tight s p loc u τ := by
  obtain ⟨d, hd, _, close⟩ := uniform_close p.based (p.Q.image L.equivFun.symm) pos
  refine ⟨min (FlatWindows.threshold p.ε) (min (τ^4) (d^2)),
    lt_min (FlatWindows.threshold_pos p.positive) (lt_min (by positivity) (by positivity)), ?_⟩
  intro C loc apart r u active small
  have ok := Detection.spaced p loc apart active
  obtain ⟨hs, rest⟩ := lt_min_iff.mp small
  obtain ⟨ht, hu⟩ := lt_min_iff.mp rest
  exact ⟨ok, hs, ht, close _ (defect_lt ok hu hd)⟩

theorem slot_in_pool {w : Space} (ok : (Detection.scene p loc u).Spaced)
    (hw : w ∈ p.Q) {x : E} (hx : x ∈ C) (slot : dist x (predict s p u w) < p.ε) :
    x ∈ Pool s p loc u := by
  refine (Detection.mem_pool ..).mpr ⟨hx, ?_⟩
  have inside : dist (predict s p u w) (u 0) + 2*p.ε ≤ p.R := ok.inset ⟨w,hw⟩
  linarith [dist_triangle x (predict s p u w) (u 0), p.collar, p.positive]

theorem tight_slot {w : Space} (hh : Tight s p loc u τ) (pos : 0 < τ)
    (hw : w ∈ p.Q) {x : E} (hx : x ∈ C) (slot : dist x (predict s p u w) < p.ε) :
    dist x (predict s p u w) < τ := by
  let j : Pool s p loc u := ⟨x, slot_in_pool hh.1 hw hx slot⟩
  let l : p.Q := ⟨w,hw⟩
  have hit := FlatWindows.Scene.flat hh.1 (p := j) (z := l) slot.le
  exact close_hit hh.1 hh.2.1 hh.2.2.1 pos (x := j) (z := l) (hit.trans_ne one_ne_zero)

variable [Fintype B]

/-- One rigid motion puts the entire inspected patch in target
coordinates. It sends the frame root to an actual cell representative. -/
theorem aligned (full : PairStabilizer.Full (b a)) (pos : 0 < τ)
    (hh : Tight s p loc u τ) (view : GoodView s p loc u) :
    ∃ (j : B) (g : Iso E) (t : E), move g t (u 0) = root L a j ∧
      Patch (physical L a) (root L a j) p.R (2*τ)
        (fun y : Pool s p loc u => move g t y.val) ∧
      ∀ w ∈ p.Q, ∀ x ∈ C, dist x (predict s p u w) < p.ε →
        dist (move g t x) (root L a j) < radius L w + 2*τ := by
  obtain ⟨j, k, correct, cover⟩ := view_coordinates full view
  obtain ⟨O, _, near⟩ := hh.2.2.2.placement
  let g := O.symm.trans k
  let y := root L a j
  let t := y - g (u 0)
  have at_root : move g t (u 0) = y := sub_add_cancel _ _
  have exact_pos (z : Space) :
      move g t (u 0 + O (L.equivFun.symm z)) = Detection.pos L k y z := by
    rw [move, map_add, ← add_assoc]
    change move g t (u 0) + k (O.symm (O _)) = _
    rw [at_root, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have estimate (x : E) (z : Space) (hz : z ∈ p.Q) (close : dist x (predict s p u z) < τ) :
      dist (move g t x) (Detection.pos L k y z) < 2*τ := by
    rw [← exact_pos, move_dist, two_mul]
    exact (dist_triangle _ (predict s p u z) _).trans_lt
      (add_lt_add close (near _ (Finset.mem_image_of_mem _ hz)))
  refine ⟨j, g, t, at_root, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    change dist (move g t x.val) y ≤ p.R at hx
    rw [root_dist at_root] at hx
    obtain ⟨z, hz, one, near⟩ := to_label hh.1 hh.2.1 hh.2.2.1 pos x hx
    exact ⟨_, (correct z hz).mp one, (dist_comm ..).trans_lt (estimate _ z hz near)⟩
  · intro x tx hx
    obtain ⟨z, rfl⟩ := Detection.pos_sur (L := L) k y x
    have hz := cover z tx ((Detection.pos_zero k y z).symm.trans_le hx)
    obtain ⟨x, close⟩ := from_label hh.1 hh.2.1 hh.2.2.1 pos hz ((correct _ hz).mpr tx)
    exact ⟨x, estimate _ z hz close⟩
  · intro w hw x hx slot
    have h := estimate x w hw (tight_slot hh pos hw hx slot)
    have hlen : dist (Detection.pos L k y w) y = radius L w := Detection.pos_zero k y w
    change dist (move g t x) y < _
    linarith [dist_triangle (move g t x) (Detection.pos L k y w) y]

section
omit [Fintype B]
variable {v : Frame E}

/-- A readout can be computed on any other finite pool containing all
particles in its support, without retaining the rest of the old pool. -/
theorem change_pool (ok : (Detection.scene p loc v).Spaced)
    {z : Space} (hz : z ∈ p.Q)
    (room : dist (predict s p v z) (u 0) + 2*p.ε ≤ p.R) :
    Detection.read p loc v z =
      ∑ y ∈ Pool s p loc u, FlatWindows.cutoff p.ε (2*p.ε)
        (dist y (predict s p v z) ^ 2) := by
  let mass (y : E) := FlatWindows.cutoff p.ε (2*p.ε) (dist y (predict s p v z) ^ 2)
  have eq : Detection.read p loc v z = ∑ y ∈ Pool s p loc v, mass y := by
    rw [Detection.read, show Periodic.raw (Detection.scene p loc v) z = _ from
      Periodic.on_query (Detection.scene p loc v) ⟨z,hz⟩]
    exact Finset.sum_coe_sort _ mass
  have support (w y : E) (inside : dist (predict s p v z) w + 2*p.ε ≤ p.R)
      (hy : y ∈ C) (hit : mass y ≠ 0) : y ∈ Detection.pool loc w p.outer := by
    have near : dist y (predict s p v z) < 2*p.ε :=
      lt_of_not_ge fun h => hit (FlatWindows.vanishes p.positive.le (by linarith [p.positive]) h)
    exact (Detection.mem_pool ..).mpr ⟨hy, by linarith [dist_triangle y (predict s p v z) w,
      p.collar]⟩
  rw [eq]
  change _ = ∑ y ∈ Pool s p loc u, mass y
  have bound : dist (predict s p v z) (v 0) + 2*p.ε ≤ p.R := ok.inset ⟨z,hz⟩
  trans ∑ y ∈ Pool s p loc v ∩ Pool s p loc u, mass y
  · symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro y hy hn
    exact by_contra fun ne => hn (Finset.mem_inter.mpr
      ⟨hy, support _ _ room ((Detection.mem_pool ..).mp hy).1 ne⟩)
  · apply Finset.sum_subset Finset.inter_subset_right
    intro y hy hn
    exact by_contra fun ne => hn (Finset.mem_inter.mpr
      ⟨support _ _ bound ((Detection.mem_pool ..).mp hy).1 ne, hy⟩)

theorem move_read (ok : (Detection.scene p loc v).Spaced)
    (g : Iso E) (t : E) {z : Space} (hz : z ∈ p.Q)
    (room : dist (predict s p (place g t v) z) (move g t (u 0)) + 2*p.ε ≤ p.R) :
    Periodic.raw (p.scene (place g t v) (fun y : Pool s p loc u => move g t y.val)) z =
      Detection.read p loc v z := by
  rw [predict_move, move_dist] at room
  let point (y : Pool s p loc u) := move g t y.val
  rw [change_pool ok hz room, show Periodic.raw (p.scene (place g t v) point) z = _ from
    Periodic.on_query (p.scene (place g t v) point) ⟨z,hz⟩, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro y _
  change FlatWindows.cutoff p.ε (2*p.ε)
    (dist (move g t y.val) (predict s p (place g t v) z) ^ 2) = _
  rw [predict_move, move_dist]

theorem moved_defect (g : Iso E) (t : E) :
    defect (template L s.u s.t) (place g t v) = defect (template L s.u s.t) v :=
  defect_place _ _ _ _

theorem frame_mass_pos (p : Plan L a s.u s.t) :
    0 < ∑ k, ‖template L s.u s.t k‖ := by
  refine Finset.sum_pos' (fun _ _ => norm_nonneg _)
    ⟨axis 0, Finset.mem_univ _, norm_pos_iff.mpr ?_⟩
  rw [p.based.2]
  exact p.basis.ne_zero _

end

/-- This radius can be prescribed before the plan is built. It does
not depend on the eventual completion of the table. -/
def required (s : FiveSystem.Setup L a i) (D : Finset Space) := 3*scale s D + 6

omit [Fintype B] in
theorem room_of_required {D : Finset Space} (h : required s D ≤ p.R) (he : p.ε ≤ 1) :
    3*scale s D + 6*p.ε ≤ p.R := by unfold required at h; linarith

variable (s p)

/-- Two-sided approximation restricted to a physical ball. Neither
configuration is restricted outside it, and the matched point may lie
just outside the ball. -/
def NearBall (C X : Set E) (g : Iso E) (t x : E) (M τ : ℝ) : Prop :=
  (∀ y ∈ C, dist y x ≤ M → ∃ z ∈ X, dist z (move g t y) < τ) ∧
  (∀ z ∈ X, dist z (move g t x) ≤ M → ∃ y ∈ C, dist (move g t y) z < τ)

/-- The same motion works around every beneficiary of this frame. The
inspection radius can be chosen from D and M alone before filling the
auxiliary table. The requested tolerance need not be known at that stage. -/
theorem beneficiary_patch (full : PairStabilizer.Full (RealData.b a))
    (D : Finset Space) (sub : D ⊆ p.Q) (M : ℝ) (room : M + scale s D + 1 ≤ p.R)
    (pos : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Set E} (loc : Detection.FiniteBalls C),
      Detection.Apart C p.ε → ∀ {r : ℝ} {u : Frame E}, p.active r u →
      (Detection.scene p loc u).penalty < δ → GoodView s p loc u →
      ∃ (j : B) (g : Iso E) (t : E), move g t (u 0) = root L a j ∧
        ∀ w ∈ D, ∀ x ∈ C, dist x (predict s p u w) < p.ε →
          dist (move g t x) (root L a j) < scale s D + 1 ∧
          NearBall C (physical L a) g t x M τ := by
  let β := min τ 1 / 2
  have hb : 0 < β := half_pos (lt_min pos one_pos)
  have small : 2*β ≤ τ := by unfold β; linarith [min_le_left τ 1]
  have margin : 2*β ≤ 1 := by unfold β; linarith [min_le_right τ 1]
  obtain ⟨δ, hd, tight⟩ := threshold s p hb
  refine ⟨δ, hd, ?_⟩
  intro C loc apart r u gate low view
  obtain ⟨j, g, t, atRoot, patch, slots⟩ :=
    aligned full hb (tight loc apart gate low) view
  refine ⟨j, g, t, atRoot, ?_⟩
  intro w hw x hx hit
  have le : radius L w ≤ scale s D :=
    (Finset.single_le_sum (f := radius L) (fun z _ => norm_nonneg _) hw).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have near : dist (move g t x) (root L a j) < scale s D + 1 :=
    (slots w (sub hw) x hx hit).trans_le (add_le_add le margin)
  refine ⟨near, ?_, ?_⟩
  · intro y hy close
    have h := dist_triangle (move g t y) (move g t x) (root L a j)
    rw [move_dist] at h
    have inside : dist (move g t y) (root L a j) ≤ p.R := by linarith
    have mem : y ∈ Pool s p loc u :=
      (Detection.mem_pool ..).mpr ⟨hy, (root_dist atRoot y).symm.trans_le
        (inside.trans p.collar.le)⟩
    obtain ⟨z, hz, close⟩ := patch.1 ⟨y,mem⟩ inside
    exact ⟨z, hz, close.trans_le small⟩
  · intro z hz close
    have inside : dist z (root L a j) ≤ p.R := by
      linarith [dist_triangle z (move g t x) (root L a j)]
    obtain ⟨y, hy⟩ := patch.2 z hz inside
    exact ⟨y.val, ((Detection.mem_pool ..).mp y.property).1, hy.trans_le small⟩

/-- The same positive threshold works for all locally finite competing
sets, all finite incidence lists, and all common beneficiaries. There is
no alignment or Hausdorff hypothesis on the competing set. -/
theorem capacity (full : PairStabilizer.Full (RealData.b a))
    (D : Finset Space) (sub : D ⊆ p.Q) (anchors : Periodic.anchors a ⊆ D)
    (q : Degree.Poly Space) (used : WindowInputs.used q ⊆ D) (select : Selects s q)
    (room : 3*scale s D + 6*p.ε ≤ p.R) :
    letI := s.coordinateAction
    letI := s.enumeration
    ∃ δ : ℝ, 0 < δ ∧ ∀ (I : Type) [Fintype I] (C : Set E) (loc : Detection.FiniteBalls C),
      Detection.Apart C p.ε → ∀ (v : I → Frame E) (z : I → Space) (x : E) (r : ℝ),
      x ∈ C → Capacity.Separated (4*p.ε) v →
      (∀ k j, v k j ∈ C) → (∀ k, p.active r (v k)) →
      (∀ k, (Detection.scene p loc (v k)).penalty < δ) →
      (∀ k, GoodView s p loc (v k)) →
      (∀ k, eval (Detection.read p loc (v k)) q ≠ 0) →
      (∀ k, z k ∈ Periodic.anchors a) →
      (∀ k, dist x (predict s p (v k) (z k)) < p.ε) →
      Fintype.card I ≤ Periodic.retainedCount a s.direction := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  have pos : 0 < 4*p.ε := by linarith [p.positive]
  have bound (j : B) :=
    ball_capacity s p full D sub anchors q used select pos (root L a j) (root_mem _)
  choose d hd count using bound
  obtain ⟨j₀, _, least⟩ := Finset.exists_min_image Finset.univ d ⟨i, Finset.mem_univ _⟩
  let mass := ∑ k, ‖template L s.u s.t k‖
  let τ := min (d j₀) mass / 2
  have hp : 0 < τ := half_pos (lt_min (hd _) (frame_mass_pos p))
  have td (j : B) : 2*τ ≤ d j := by
    unfold τ
    linarith [min_le_left (d j₀) mass, least j (Finset.mem_univ j)]
  have tm : 2*τ ≤ mass := by unfold τ; linarith [min_le_right (d j₀) mass]
  obtain ⟨δ, hδ, tight⟩ := threshold s p hp
  refine ⟨min δ ((d j₀)^2), lt_min hδ (sq_pos_of_pos (hd j₀)), ?_⟩
  intro I finI C loc apart v z x r hx sep vertices gates penal views keep tags slots
  rcases isEmpty_or_nonempty I with empty | nonempty
  · simp
  obtain ⟨k₀⟩ := nonempty
  let u := v k₀
  have ready : Tight s p loc u τ :=
    tight loc apart (gates k₀) ((penal k₀).trans_le (min_le_left ..))
  obtain ⟨j, g, t, atRoot, patch, beneficiary⟩ := aligned full hp ready (views k₀)
  have hz (k : I) := anchors (tags k)
  let y : Pool s p loc u := ⟨x, slot_in_pool ready.1 (sub (hz k₀)) hx (slots k₀)⟩
  let point (l : Pool s p loc u) := move g t l.val
  let W (k : I) := place g t (v k)
  have near : dist (point y) (root L a j) ≤ scale s D := by
    have h := beneficiary (z k₀) (sub (hz k₀)) x hx (slots k₀)
    have hz0 := Finset.single_le_sum (f := radius L)
      (fun _ _ => norm_nonneg _) (hz k₀)
    change dist (move g t x) (root L a j) ≤ mass + ∑ z ∈ D, radius L z
    linarith
  have active (k : I) : p.active p.width (W k) := by
    refine ⟨p.width_pos, le_rfl, ?_⟩
    rw [show W k = place g t (v k) from rfl, gate_invariant]
    have small := (gate_support _ _ (gates k).1 (gates k).2.2).trans_le
      (pow_le_pow_left₀ (gates k).1.le (gates k).2.1 2)
    rw [gate, FlatWindows.cutoff, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le]
    exact div_pos (sub_pos.mpr small) (by nlinarith [p.width_pos])
  have serve (k : I) : dist (point y) (predict s p (W k) (z k)) < 2*p.ε := by
    change dist (move g t x) (predict s p (place g t (v k)) (z k)) < 2*p.ε
    rw [predict_move, move_dist]
    linarith [slots k, p.positive]
  have reach (k : I) := radius_control s p D sub (active k) near (hz k) (serve k)
  refine count j I W (Pool s p loc u) point z y near ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ tags serve
  · intro l h
    obtain ⟨w, hw, le⟩ := patch.1 l (h.trans room)
    exact ⟨w, hw, le.trans_le (td j)⟩
  · intro w hw h
    obtain ⟨l, le⟩ := patch.2 w hw (h.trans room)
    exact ⟨l, le.trans_le (td j)⟩
  · intro k l ne
    have eq : dist (W k) (W l) = dist (v k) (v l) := by
      apply le_antisymm
      · apply (dist_pi_le_iff dist_nonneg).mpr
        intro m
        exact (move_dist g t (v k m) (v l m)).trans_le (dist_le_pi_dist (v k) (v l) m)
      · apply (dist_pi_le_iff dist_nonneg).mpr
        intro m
        exact (move_dist g t (v k m) (v l m)).symm.trans_le (dist_le_pi_dist (W k) (W l) m)
    rw [eq]
    exact sep k l ne
  · intro k m
    have le : dist (move g t (v k m)) (root L a j) ≤ p.R := ((reach k).1 m).trans room
    rw [root_dist atRoot] at le
    exact ⟨⟨v k m, (Detection.mem_pool ..).mpr
      ⟨vertices k m, le.trans p.collar.le⟩⟩, rfl⟩
  · intro k
    rw [show W k = place g t (v k) from rfl, defect_place]
    exact (defect_lt (Detection.spaced p loc apart (gates k))
      ((penal k).trans_le (min_le_right ..)) (hd j₀)).trans_le (least j (Finset.mem_univ _))
  · intro l m ne
    unfold point
    rw [move_dist]
    exact apart _ ((Detection.mem_pool ..).mp l.property).1 _
      ((Detection.mem_pool ..).mp m.property).1 (fun h => ne (Subtype.ext h))
  · intro k
    have eq : eval (Periodic.raw (p.scene (W k) point)) q =
        eval (Detection.read p loc (v k)) q := by
      apply WindowInputs.eval_agree
      intro w hw
      apply move_read (u := u) (Detection.spaced p loc apart (gates k)) g t (sub (used hw))
      rw [atRoot]
      exact ((reach k).2 _ (used hw)).trans room
    exact eq.trans_ne (keep k)

end
end PairLab.ApproxPatch
