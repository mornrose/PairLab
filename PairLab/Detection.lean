module

public import PairLab.Template
public import PairLab.Overlap

@[expose] public section

/-!
Actual rounded occupation sums on a possibly infinite locally finite
candidate. For a placed exact template, the only information needed to
transfer activation is presence of the frame vertices and agreement in
the open support balls of the finitely many orientation queries.
-/
namespace PairLab.Detection
open Geometry FrameWindow FlatWindows Template RealData PairStabilizer
open scoped Classical Matrix
noncomputable section

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
  {v : Fin 3 → Space} {t : ℤ} {C : Set E}

def FiniteBalls (C : Set E) := ∀ x : E, ∀ R : ℝ, {y ∈ C | dist y x ≤ R}.Finite
def Apart (C : Set E) (ε : ℝ) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4*ε ≤ dist x y

def pool (loc : FiniteBalls C) (x : E) (R : ℝ) : Finset E := (loc x R).toFinset

omit [InnerProductSpace ℝ E] in
theorem mem_pool (loc : FiniteBalls C) (x : E) (R : ℝ) (y : E) :
    y ∈ pool loc x R ↔ y ∈ C ∧ dist y x ≤ R := Set.Finite.mem_toFinset _

variable (p : Plan L a v t) (loc : FiniteBalls C)

def scene (u : Frame E) := p.scene u (fun y : pool loc (u 0) p.outer => y.val)

def read (u : Frame E) : Space → ℝ := Periodic.raw (scene p loc u)

def Active (r : ℝ) (A : Degree.Poly Space) (u : Frame E) : Prop :=
  (∀ j, u j ∈ C) ∧ p.active r u ∧ MvPolynomial.eval (read p loc u) A ≠ 0

theorem spaced (apart : Apart C p.ε) {r : ℝ} {u : Frame E} (hu : p.active r u) :
    (scene p loc u).Spaced := by
  apply indexed_spaced L (p.close hu) p.positive p.radius_pos.le p.collar p.inset p.labels
  intro y z h
  exact apart y.val ((mem_pool ..).mp y.property).1 z.val ((mem_pool ..).mp z.property).1
    (fun e => h (Subtype.ext e))

def pos (L : Module.Basis (Fin 3) ℝ E) (g : E ≃ₗᵢ[ℝ] E) (x : E) (z : Space) :=
  x + g (L.equivFun.symm z)

def vertices (L : Module.Basis (Fin 3) ℝ E) (v : Fin 3 → Space) (t : ℤ) :=
  Finset.univ.image fun i => L.equivFun (template L v t i)

theorem position_dist (g : E ≃ₗᵢ[ℝ] E) (x : E) (z w : Space) :
    dist (pos L g x z) (pos L g x w) = ‖L.equivFun.symm (z-w)‖ := by
  rw [pos, pos, dist_add_left, g.isometry.dist_eq, dist_eq_norm, map_sub]

theorem pos_zero (g : E ≃ₗᵢ[ℝ] E) (x : E) (z : Space) :
    dist (pos L g x z) x = ‖L.equivFun.symm z‖ := by
  rw [pos, dist_eq_norm, add_sub_cancel_left, g.norm_map]

theorem pos_inj (g : E ≃ₗᵢ[ℝ] E) (x : E) : Function.Injective (pos L g x) :=
  fun _ _ h => L.equivFun.symm.injective (g.injective (add_left_cancel h))

theorem pos_sur (g : E ≃ₗᵢ[ℝ] E) (x : E) : Function.Surjective (pos L g x) :=
  fun y => ⟨L.equivFun (g.symm (y - x)), by
    rw [pos, LinearEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]⟩

theorem gate_exact (g : E ≃ₗᵢ[ℝ] E) (x : E) {r : ℝ} (hr : 0 < r) :
    gate (template L v t) r (place g x (template L v t)) = 1 := by
  apply gate_one _ _ hr
  rw [defect_place, (defect_zero_iff _ _).mpr (fun _ _ => rfl)]
  exact sq_nonneg _

theorem pred_exact (g : E ≃ₗᵢ[ℝ] E) (x : E) (z : Space) :
    T p.basis (place g x (template L v t)) (L.equivFun.symm z) = pos L g x z := by
  have hl : linearPart p.basis (template L v t) = LinearMap.id := by
    apply p.basis.ext
    intro i
    rw [linearPart, Module.Basis.constr_basis, FrameWindow.center, p.based.1, sub_zero, p.based.2]
    rfl
  rw [T_covariant, T, p.based.1, hl, LinearMap.id_apply, zero_add, pos]

include loc in
theorem relative_finite (g : E ≃ₗᵢ[ℝ] E) (x : E) (z : Space) :
    {w | pos L g x w ∈ C ∧ ‖L.equivFun.symm (w-z)‖ < 2*p.ε}.Finite := by
  apply ((loc (pos L g x z) (2*p.ε)).preimage (pos_inj (L := L) g x).injOn).subset
  exact fun w hw => ⟨hw.1, (position_dist g x w z).trans_le hw.2.le⟩

def support (g : E ≃ₗᵢ[ℝ] E) (x : E) (z : Space) : Finset Space :=
  (relative_finite p loc g x z).toFinset

theorem mem_support (g : E ≃ₗᵢ[ℝ] E) (x : E) (z w : Space) :
    w ∈ support p loc g x z ↔ pos L g x w ∈ C ∧ ‖L.equivFun.symm (w-z)‖ < 2*p.ε :=
  Set.Finite.mem_toFinset _

/-- At an exact placement, rewriting the finite physical sum in template
coordinates removes its dependence on the outer enumeration. -/
theorem read_exact (g : E ≃ₗᵢ[ℝ] E) (x : E) {z : Space} (hz : z ∈ p.Q) :
    read p loc (place g x (template L v t)) z =
      ∑ w ∈ support p loc g x z, cutoff p.ε (2*p.ε) (‖L.equivFun.symm (w-z)‖ ^ 2) := by
  let u := place g x (template L v t)
  have hu : u 0 = x := by simp [u, place, p.based.1]
  let mass (y : E) := cutoff p.ε (2*p.ε) (dist y (pos L g x z) ^ 2)
  have raw : read p loc u z = ∑ y ∈ pool loc x p.outer, mass y := by
    rw [read, show Periodic.raw (scene p loc u) z = _ from
      Periodic.on_query (scene p loc u) ⟨z,hz⟩]
    change (∑ y : pool loc (u 0) p.outer,
        cutoff p.ε (2*p.ε) (dist y.val (T p.basis u (L.equivFun.symm z)) ^ 2)) = _
    rw [pred_exact p g x z, hu]
    exact Finset.sum_coe_sort _ mass
  have sub : (support p loc g x z).image (pos L g x) ⊆ pool loc x p.outer := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hc, hd⟩ := (mem_support ..).mp hw
    apply (mem_pool ..).mpr
    refine ⟨hc, ?_⟩
    have h := dist_triangle (pos L g x w) (pos L g x z) x
    rw [position_dist, pos_zero g x z] at h
    have hin := p.inset _ hz
    unfold Template.radius at hin
    linarith only [h, hd, hin, p.collar, p.positive]
  rw [raw, ← Finset.sum_subset sub, Finset.sum_image (pos_inj g x).injOn]
  · exact Finset.sum_congr rfl fun w _ => by simp only [mass, position_dist]
  · intro y hy hmiss
    obtain ⟨w, rfl⟩ := pos_sur (L := L) g x y
    apply vanishes p.positive.le (by linarith [p.positive])
    rw [position_dist]
    exact le_of_not_gt fun h => hmiss (Finset.mem_image.mpr ⟨w,
      (mem_support ..).mpr ⟨((mem_pool ..).mp hy).1, h⟩, rfl⟩)

variable {r : ℝ} (A : Degree.Poly Space)

/-- The two ambient sets may differ everywhere outside the indicated
vertex list and the support balls of the orientation polynomial. -/
theorem transfer {C' : Set E} (loc' : FiniteBalls C')
    (g h : E ≃ₗᵢ[ℝ] E) (x y : E) (hr : 0 < r)
    (used : WindowInputs.used A ⊆ p.Q)
    (verts : ∀ i, x + g (template L v t i) ∈ C ↔ y + h (template L v t i) ∈ C')
    (agree : ∀ z ∈ WindowInputs.used A, ∀ w, ‖L.equivFun.symm (w-z)‖ < 2*p.ε →
      (pos L g x w ∈ C ↔ pos L h y w ∈ C')) :
    Active p loc r A (place g x (template L v t)) ↔
      Active p loc' r A (place h y (template L v t)) := by
  have he : MvPolynomial.eval (read p loc (place g x (template L v t))) A =
      MvPolynomial.eval (read p loc' (place h y (template L v t))) A := by
    apply WindowInputs.eval_agree
    intro z hz
    have eq : support p loc g x z = support p loc' h y z := by
      ext w
      rw [mem_support, mem_support]
      exact and_congr_left (agree z hz w)
    rw [read_exact p loc g x (used hz), read_exact p loc' h y (used hz), eq]
  rw [Active, Active, he, Plan.active, Plan.active, gate_exact g x hr, gate_exact h y hr]
  exact and_congr (forall_congr' verts) Iff.rfl

def candidate (C : Set E) : Ledger.Pattern E := fun y => decide (y ∈ C)

def anchor (L : Module.Basis (Fin 3) ℝ E) (g : E ≃ₗᵢ[ℝ] E) (o : E)
    (j : Ledger.Address) := pos L g o (Overlap.center j)

theorem at_anchor (g : E ≃ₗᵢ[ℝ] E) (o : E) (j : Ledger.Address) (z : Space) :
    pos L g (anchor L g o j) z = pos L g o (Overlap.center j + z) := by
  simp only [anchor, pos, map_add, add_assoc]

theorem root_at (g : E ≃ₗᵢ[ℝ] E) (o : E) :
    anchor L g o 0 = o := by simp [anchor, pos, Overlap.center_zero]

theorem pull_mem (g : E ≃ₗᵢ[ℝ] E) (o : E) (j : Ledger.Address) (z : Space) :
    Overlap.readPhysical L g o (candidate C) (Overlap.center j + z) = true ↔
      pos L g (anchor L g o j) z ∈ C := by
  rw [at_anchor]
  exact decide_eq_true_eq.to_iff

variable [Fintype B] {G : Type} [Group G] [DistribMulAction G Space]

def Accurate (G : Type) [Group G] [DistribMulAction G Space] (u : Frame E) : Prop :=
  (scene p loc u).penalty = 0 ∧ LocalModel.View G q (b a) a p.Q (read p loc u)

theorem contains (z : Space) (hz : z ∈ Overlap.carrier a) (hr : ‖L.equivFun.symm z‖ ≤ p.R) :
    z ∈ p.Q := by
  obtain ⟨i,j,he⟩ := (mem_differences _).mp hz
  apply p.included
  refine (p.exact_V z).mpr ⟨?_,hr⟩
  refine ⟨L.equivFun.symm (a i), ?_, ?_⟩
  · change L.equivFun (L.equivFun.symm (a i)) ∈ CommonRead.points a
    rw [LinearEquiv.apply_symm_apply, point_iff]
    exact ⟨i,rfl⟩
  · change L.equivFun (_ + _) ∈ CommonRead.points a
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, point_iff]
    exact ⟨j, by rw [map_add]; exact he⟩

theorem patch (apart : Apart C p.ε) (g : E ≃ₗᵢ[ℝ] E) (o : E) (j : Ledger.Address)
    (hit : Active p loc r A (place g (anchor L g o j) (template L v t)))
    (ok : Accurate p loc G (place g (anchor L g o j) (template L v t))) :
    ∃ s : Overlap.Pose G a, Overlap.accurate L a p.R j (Overlap.readPhysical L g o (candidate C)) s := by
  let x := anchor L g o j
  let u := place g x (template L v t)
  have hu : u 0 = x := by simp [u, place, p.based.1]
  refine Overlap.accurate_scene L a G (scene p loc u) (spaced p loc apart hit.2.1)
    ok.1 le_rfl (contains p) g ?_ j _ ?_ ok.2
  · intro z
    change T p.basis u (L.equivFun.symm z.val) = u 0 + _
    rw [hu, pred_exact p g x]
    rfl
  · intro z hz
    rw [pull_mem]
    change pos L g x z ∈ C ↔ ∃ y : pool loc (u 0) p.outer, y.val = u 0 + _
    rw [hu]
    have hd : dist (pos L g x z) x ≤ p.outer := (pos_zero g x z).trans_le (hz.trans p.collar.le)
    exact ⟨fun h => ⟨⟨_, (mem_pool ..).mpr ⟨h, hd⟩⟩, rfl⟩,
      fun ⟨y,hy⟩ => (show y.val = pos L g x z from hy) ▸ ((mem_pool ..).mp y.property).1⟩

/-- Leave the entire support balls of the orientation tests in the
current checked region after a single period step. -/
def Room : Prop :=
  Overlap.radius L (Periodic.anchors a) (Overlap.queries (vertices L v t) A) + 2*p.ε ≤ p.R

theorem activate_next (room : Room p A) (used : WindowInputs.used A ⊆ p.Q)
    (g : E ≃ₗᵢ[ℝ] E) (o : E) {j k : Ledger.Address} (e : Ledger.Step j k)
    (hit : Active p loc r A (place g (anchor L g o j) (template L v t)))
    {s : Overlap.Pose G a}
    (correct : Overlap.accurate L a p.R j (Overlap.readPhysical L g o (candidate C)) s) :
    Active p loc r A (place g (anchor L g o k) (template L v t)) := by
  let Q := Overlap.queries (vertices L v t) A
  let R := Overlap.radius L (Periodic.anchors a) Q
  have hR : R + 2*p.ε ≤ p.R := room
  have transfer_at (z : Space) (hz : z ∈ Q) (w : Space) (hw : ‖L.equivFun.symm (w-z)‖ < 2*p.ε) :
      pos L g (anchor L g o j) w ∈ C ↔ pos L g (anchor L g o k) w ∈ C := by
    have small : ‖L.equivFun.symm z‖ ≤ R := by
      have h : Overlap.center j + z ∈ Overlap.patch L R j :=
        Overlap.translated_inside L le_rfl (by simp) (Finset.mem_union_right _ hz)
      simpa only [Overlap.patch, Set.mem_ofPred_eq, add_sub_cancel_left] using h
    have here : Overlap.center j + w ∈ Overlap.patch L p.R j := by
      change ‖L.equivFun.symm (Overlap.center j + w - Overlap.center j)‖ ≤ _
      rw [add_sub_cancel_left]
      have h := (norm_add_le (L.equivFun.symm z) (L.equivFun.symm (w-z))).trans
        ((add_le_add small hw.le).trans hR)
      rwa [← map_add, add_sub_cancel] at h
    have there : Overlap.center k + w ∈ Overlap.patch L p.R j :=
      Overlap.next_margin L hR e hz (by rw [add_sub_add_left_eq_sub]; exact hw.le)
    rw [← pull_mem, ← pull_mem, Overlap.on_patch L a correct _ here,
      Overlap.on_patch L a correct _ there, Overlap.model_period, Overlap.model_period]
  apply (transfer p loc A loc g g (anchor L g o j) (anchor L g o k)
    hit.2.1.1 used ?_ ?_).mp hit
  · intro i
    let z := L.equivFun (template L v t i)
    have hz : z ∈ Q := Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => L.equivFun (template L v t i)) (Finset.mem_univ i))
    simpa only [pos, z, LinearEquiv.symm_apply_apply] using
      transfer_at z hz z (by rw [sub_self, map_zero, norm_zero]; linarith [p.positive])
  · exact fun z hz => transfer_at z (Finset.mem_union_right _ hz)

omit [Fintype B] in
theorem exact_read (g : E ≃ₗᵢ[ℝ] E) (x : E) (apart : Apart C p.ε)
    (hr : 0 < r) (small : r ≤ p.width)
    (zero : (scene p loc (place g x (template L v t))).penalty = 0)
    {z : Space} (hz : z ∈ p.Q) :
    read p loc (place g x (template L v t)) z =
      if pos L g x z ∈ C then 1 else 0 := by
  let u := place g x (template L v t)
  have hu : u 0 = x := by simp [u, place, p.based.1]
  let S := scene p loc u
  have active : p.active r u := ⟨hr,small,(gate_exact g x hr).trans_ne one_ne_zero⟩
  have ok : S.Spaced := spaced p loc apart active
  let w : p.Q := ⟨z,hz⟩
  have pred : S.prediction w = pos L g x z := pred_exact p g x z
  change Periodic.raw S w.val = _
  rw [Periodic.on_query S w]
  split
  next h =>
    have hd : dist (pos L g x z) (u 0) ≤ p.outer := by
      rw [hu, pos_zero]
      exact (p.strictly_inside hz).le.trans p.collar.le
    let y : pool loc (u 0) p.outer := ⟨_, (mem_pool ..).mpr ⟨h,hd⟩⟩
    have hdist : dist (S.point y) (S.prediction w) ≤ S.ε :=
      (dist_eq_zero.mpr pred.symm).trans_le p.positive.le
    have eq := FlatWindows.Scene.flat ok hdist
    exact (FlatWindows.Scene.occupancy_eq ok (eq.trans_ne one_ne_zero)).trans eq
  next h =>
    apply Finset.sum_eq_zero
    intro y _
    by_contra hne
    have hy : y.val = pos L g x z := (FlatWindows.Scene.hit_exact ok zero hne).trans pred
    exact h (hy ▸ ((mem_pool ..).mp y.property).1)

omit [Fintype B] in
/-- The Boolean detector is used only after zero geometric error has
been established. No comparison of raw and rounded reads is needed on
an arbitrary approximate frame. -/
theorem active_iff_detect (g : E ≃ₗᵢ[ℝ] E) (o : E) (j : Ledger.Address)
    (apart : Apart C p.ε) (hr : 0 < r) (small : r ≤ p.width)
    (used : WindowInputs.used A ⊆ p.Q)
    (zero : (scene p loc (place g (anchor L g o j) (template L v t))).penalty = 0) :
    Active p loc r A (place g (anchor L g o j) (template L v t)) ↔
      Overlap.detect (vertices L v t) A j (Overlap.readPhysical L g o (candidate C)) := by
  let x := anchor L g o j
  let u := place g x (template L v t)
  let Y := Overlap.readPhysical L g o (candidate C)
  have test : MvPolynomial.eval (read p loc u) A =
      MvPolynomial.eval (fun z => if Y (Overlap.center j + z) then (1 : ℝ) else 0) A := by
    apply WindowInputs.eval_agree
    intro z hz
    rw [exact_read p loc g x apart hr small zero (used hz)]
    exact ite_congr (propext (pull_mem g o j z).symm) (fun _ => rfl) (fun _ => rfl)
  have hv : (∀ i, u i ∈ C) ↔ ∀ z ∈ vertices L v t, Y (Overlap.center j + z) = true := by
    constructor
    · intro h z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      apply (pull_mem ..).mpr
      rw [pos, LinearEquiv.symm_apply_apply]
      exact h i
    · intro h i
      have he := (pull_mem ..).mp (h (L.equivFun (template L v t i))
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rwa [pos, LinearEquiv.symm_apply_apply] at he
  have hit : p.active r u := ⟨hr,small,(gate_exact g x hr).trans_ne one_ne_zero⟩
  change ((∀ i, u i ∈ C) ∧ p.active r u ∧ MvPolynomial.eval (read p loc u) A ≠ 0) ↔ _
  rw [hv, test, and_iff_right hit]
  rfl

/-! ## From the first actual active frame to global congruence -/

theorem all_active (apart : Apart C p.ε) (room : Room p A)
    (used : WindowInputs.used A ⊆ p.Q)
    (correct : ∀ u, Active p loc r A u → Accurate p loc G u)
    (g : E ≃ₗᵢ[ℝ] E) (o : E) (init : Active p loc r A (place g o (template L v t))) :
    ∀ j, Active p loc r A (place g (anchor L g o j) (template L v t)) := by
  apply Ledger.propagate_axes
  · rw [root_at]
    exact init
  · intro j k step active
    obtain ⟨label, good⟩ := patch p loc A apart g o j active (correct _ active)
    exact activate_next p loc A room used g o step active good

omit [Fintype B] in
theorem placement_of_zero (apart : Apart C p.ε) {u : Frame E}
    (hit : Active p loc r A u) (hz : (scene p loc u).penalty = 0) :
    ∃ g : E ≃ₗᵢ[ℝ] E, u = place g (u 0) (template L v t) := by
  have ok := spaced p loc apart hit.2.1
  have hd : defect (template L v t) u = 0 := by
    apply Finset.sum_eq_zero
    intro ij _
    have hr : residual (template L v t) u ij = 0 := FlatWindows.Scene.residual_zero ok hz ij
    rw [hr, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨g, h, _⟩ := FrameWindow.exact_placement p.based hd
  exact ⟨g, funext h⟩

theorem global (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (compat : ∀ (g : G) x, L.equivFun.symm (g • x) = ρ g (L.equivFun.symm x))
    (full : Full (b a)) (apart : Apart C p.ε) (room : Room p A)
    (used : WindowInputs.used A ⊆ p.Q)
    (correct : ∀ u, Active p loc r A u → Accurate p loc G u)
    (start : ∃ u, Active p loc r A u) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (x : E), ∀ y : E,
      x + O y ∈ C ↔ y ∈ FrameMatrix.physical L a := by
  obtain ⟨u, hu⟩ := start
  obtain ⟨g, hg⟩ := placement_of_zero p loc A apart hu (correct _ hu).1
  have all := all_active p loc A apart room used correct g (u 0)
    (by rw [← hg]; exact hu)
  have detected : Overlap.detect (vertices L v t) A 0
      (Overlap.readPhysical L g (u 0) (candidate C)) :=
    (active_iff_detect p loc A g (u 0) 0 apart hu.2.1.1 hu.2.1.2.1 used
      (correct _ (all 0)).1).mp (all 0)
  have hR : Overlap.radius L (Periodic.anchors a) (Overlap.queries (vertices L v t) A) ≤ p.R :=
    (le_add_of_nonneg_right (show 0 ≤ 2*p.ε by linarith [p.positive])).trans room
  obtain ⟨O, x, eq⟩ := Overlap.congruent L a (vertices L v t) A ρ compat full hR
    g (u 0) (candidate C) detected
    (fun j _ => patch p loc A apart g (u 0) j (all j) (correct _ (all j)))
  exact ⟨O, x, fun y => (decide_eq_true_eq.to_iff.symm).trans (eq y)⟩

section Setup
variable {i : B} (s : FiveSystem.Setup L a i)

/-- The margin and the orientation query inclusion can always be arranged
when choosing the geometric plan. They depend only on the target data. -/
theorem prepare (initial : Finset Space) (lower : ℝ) {cap : ℝ} (hcap : 0 < cap) :
    ∃ p : Plan L a s.u s.t, initial ⊆ p.Q ∧ lower < p.R ∧ p.ε < cap ∧
      WindowInputs.used A ⊆ p.Q ∧ Room p A := by
  let M := Overlap.radius L (Periodic.anchors a) (Overlap.queries (vertices L s.u s.t) A)
  obtain ⟨p, sub, h, he⟩ := Template.prepare s (initial ∪ WindowInputs.used A)
    (max lower (M + 2*cap)) hcap
  obtain ⟨hl, hm⟩ := max_lt_iff.mp h
  exact ⟨p, Finset.subset_union_left.trans sub, hl, he, Finset.subset_union_right.trans sub,
    show M + 2*p.ε ≤ p.R by linarith⟩

/-- The physical isometry is supplied by the actual setup group. The
candidate may be infinite and need not have any prescribed periods. -/
theorem congruent (p : Plan L a s.u s.t)
    (full : Full (b a)) (apart : Apart C p.ε) (room : Room p A)
    (used : WindowInputs.used A ⊆ p.Q) :
    letI := s.coordinateAction
    (∀ u, Active p loc r A u → Accurate p loc s.group u) →
    (∃ u, Active p loc r A u) →
    ∃ (O : E ≃ₗᵢ[ℝ] E) (x : E), ∀ y : E,
      x + O y ∈ C ↔ y ∈ FrameMatrix.physical L a := by
  let := s.coordinateAction
  apply global p loc A s.group.subtype _ full apart room used
  intro g z
  change L.equivFun.symm (FrameMatrix.matrix L g.val *ᵥ z) = g.val _
  rw [FrameMatrix.matrix_apply, LinearEquiv.symm_apply_apply]

end Setup

end
end PairLab.Detection
