module

public import PairLab.FrameWindow
public import PairLab.FiveSystem

@[expose] public section

/-!
Complete the finite query list in physical distance, for all exact frame
directions at once. The extra labels are inverse images of bounded target
differences. Their definition does not require a common lattice for the
target and a competing configuration.
-/
namespace PairLab.Template
open Geometry FrameMatrix FrameWindow
open scoped Classical Matrix
noncomputable section

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Module.Basis (Fin 3) ℝ E) (a : B → Space)

def difference (v : E) : Prop := ∃ x ∈ physical L a, x + v ∈ physical L a

def radius (z : Space) := ‖L.equivFun.symm z‖

theorem difference_of_points {x y : E} (hx : x ∈ physical L a) (hy : y ∈ physical L a) :
    difference L a (y - x) :=
  ⟨x, hx, by rw [add_sub_cancel]; exact hy⟩

private theorem finite_gap {K : Set ℝ} (fin : K.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d ∈ K, 0 < d → δ ≤ d := by
  let S := insert 1 {d ∈ K | 0 < d}
  have hf : {d ∈ K | 0 < d}.Finite := fin.subset fun _ h => h.1
  have hs : S.Finite := hf.insert _
  obtain ⟨δ, hd, lo⟩ := Set.exists_min_image S id hs ⟨1, Set.mem_insert _ _⟩
  refine ⟨δ, ?_, lo 1 (Set.mem_insert _ _), fun d hk hp => lo d (Set.mem_insert_of_mem _ ⟨hk,hp⟩)⟩
  rcases hd with rfl | h
  · exact one_pos
  · exact h.2

variable [Fintype B]

/-- Find a shell above an arbitrary cutoff, excluding even its two
boundary radii. It suffices to examine differences of length at most M+1. -/
theorem shell_gap (M : ℝ) :
    ∃ R outer : ℝ, M < R ∧ R < outer ∧
      ∀ v, difference L a v → ‖v‖ ≤ outer → ‖v‖ ≤ M := by
  have fin := (physical_differences L a (M+1)).image (fun v => ‖v‖ - M)
  obtain ⟨δ, pos, small, gap⟩ := finite_gap fin
  refine ⟨M + δ/3, M + 2*δ/3, by linarith, by linarith, ?_⟩
  intro v hv h
  by_contra! hgt
  have hd := gap _ ⟨v, ⟨hv, by linarith⟩, rfl⟩ (sub_pos.mpr hgt)
  linarith

/-- A common positive lower bound on particle separation and on
physical separation of distinct labels in the completed list. -/
theorem spacing (Q : Finset Space) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → δ ≤ dist x y) ∧
      ∀ z ∈ Q, ∀ w ∈ Q, z ≠ w → δ ≤ dist (L.equivFun.symm z) (L.equivFun.symm w) := by
  have fin := ((physical_differences L a 1).image (fun v => ‖v‖)).union
    (Q.finite_toSet.image2 (fun z w => dist (L.equivFun.symm z) (L.equivFun.symm w))
      Q.finite_toSet)
  obtain ⟨δ, pos, small, gap⟩ := finite_gap fin
  refine ⟨δ, pos, ?_, ?_⟩
  · intro x hx y hy ne
    rw [dist_eq_norm]
    rcases le_total ‖x-y‖ 1 with h | h
    · exact gap _ (Or.inl ⟨x-y, ⟨difference_of_points L a hy hx, h⟩, rfl⟩)
        (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    · exact small.trans h
  · intro z hz w hw ne
    exact gap _ (Or.inr ⟨z, hz, w, hw, rfl⟩)
      (dist_pos.mpr (fun h => ne (L.equivFun.symm.injective h)))

omit [Fintype B] in
/-- V is the unrotated difference table. Q also contains the queries
and all rotated views, including the ones the orientation filter rejects. -/
structure Plan (v : Fin 3 → Space) (t : ℤ) where
  basis : Module.Basis (Fin 3) ℝ E
  based : Based basis (template L v t)
  V : Finset Space
  Q : Finset Space
  R : ℝ
  outer : ℝ
  ε : ℝ
  width : ℝ
  radius_pos : 0 < R
  collar : R < outer
  positive : 0 < ε
  width_pos : 0 < width
  included : V ⊆ Q
  exact_V : ∀ z, z ∈ V ↔ difference L a (L.equivFun.symm z) ∧ radius L z ≤ R
  no_shell : ∀ d, difference L a d → ‖d‖ ≤ outer → ‖d‖ < R
  all_views : ∀ g ∈ directions L a (five v t), ∀ d, difference L a d →
    ‖d‖ ≤ outer → L.equivFun (g.symm d) ∈ Q
  inset : ∀ z ∈ Q, radius L z + 3*ε ≤ R
  labels : ∀ z ∈ Q, ∀ w ∈ Q, z ≠ w → 6*ε ≤ dist (L.equivFun.symm z) (L.equivFun.symm w)
  separation : ∀ x ∈ physical L a, ∀ y ∈ physical L a, x ≠ y → 6*ε ≤ dist x y
  window : ∀ r : ℝ, 0 < r → r ≤ width → ∀ u : Frame E, gate (template L v t) r u ≠ 0 →
    Close basis (template L v t) (Q.image L.equivFun.symm) ε u ∧
      ((∀ i, u i ∈ physical L a) → defect (template L v t) u = 0 ∧ gate (template L v t) r u = 1)

/-- The initial list and lower bound for the radius are prescribed first.
An additional upper bound on the plateau radius may be arbitrarily small. -/
theorem choose {v : Fin 3 → Space} (lin : LinearIndependent ℝ v) (t : ℤ)
    (initial : Finset Space) (lower : ℝ) {cap : ℝ} (hcap : 0 < cap) :
    ∃ p : Plan L a v t, initial ⊆ p.Q ∧ lower < p.R ∧ p.ε < cap := by
  let M := max lower 1 + ∑ z ∈ initial, radius L z
  have nonneg (z : Space) : 0 ≤ radius L z := norm_nonneg _
  have total := Finset.sum_nonneg (s := initial) fun z _ => nonneg z
  have big : max lower 1 ≤ M := le_add_of_nonneg_right total
  have pos : 1 ≤ M := (le_max_right _ _).trans big
  obtain ⟨R, outer, hR, ho, gap⟩ := shell_gap L a M
  let D := {d | difference L a d ∧ ‖d‖ ≤ M}
  have finite : D.Finite := physical_differences L a M
  let V := (finite.image L.equivFun).toFinset
  let G := directions L a (five v t)
  have hG : G.Finite := directions_finite L a lin (Set.subset_insert ..)
  let images := (hG.image2 (fun g d => L.equivFun (g.symm d)) finite).toFinset
  let Q := initial ∪ V ∪ images
  have imMem (z : Space) : z ∈ images ↔
      ∃ g ∈ G, ∃ d ∈ D, L.equivFun (g.symm d) = z := Set.Finite.mem_toFinset _
  have vMem (z : Space) : z ∈ V ↔ L.equivFun.symm z ∈ D := by
    change z ∈ (finite.image L.equivFun).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    exact ⟨by rintro ⟨d, hd, rfl⟩; simpa using hd,
      fun h => ⟨_, h, L.equivFun.apply_symm_apply z⟩⟩
  have small (z : Space) (hz : z ∈ Q) : radius L z ≤ M := by
    rcases Finset.mem_union.mp hz with h | h
    · rcases Finset.mem_union.mp h with h | h
      · have he := Finset.single_le_sum (f := radius L) (fun z _ => nonneg z) h
        unfold M
        exact he.trans (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_right ..)))
      · exact ((vMem _).mp h).2
    · obtain ⟨g, _, d, hd, rfl⟩ := (imMem _).mp h
      rw [radius, LinearEquiv.symm_apply_apply, g.symm.norm_map]
      exact hd.2
  obtain ⟨σ, hs, particles, labels⟩ := spacing L a Q
  obtain ⟨b, hb⟩ := template_based L lin t
  let ε := min cap (min σ (R-M)) / 6
  have ep : 0 < ε := div_pos (lt_min hcap (lt_min hs (sub_pos.mpr hR))) (by norm_num)
  have lim : 6*ε ≤ min cap (min σ (R-M)) := by unfold ε; linarith
  have es : 6*ε ≤ σ := lim.trans ((min_le_right ..).trans (min_le_left ..))
  have em : 6*ε ≤ R-M := lim.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨w, hw, _, gate_ok⟩ := periodic_gate L a hb (Q.image L.equivFun.symm) ep
  refine ⟨⟨b, hb, V, Q, R, outer, ε, w, by linarith, ho, ep, hw, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, gate_ok⟩, ?_, ((le_max_left _ _).trans big).trans_lt hR, ?_⟩
  · exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  · intro z
    rw [vMem]
    exact ⟨fun h => ⟨h.1, h.2.trans hR.le⟩,
      fun h => ⟨h.1, gap _ h.1 (h.2.trans ho.le)⟩⟩
  · exact fun d hd hn => (gap d hd hn).trans_lt hR
  · intro g hg d hd hn
    exact Finset.mem_union_right _ ((imMem _).mpr
      ⟨g, hg, d, ⟨hd, gap d hd hn⟩, rfl⟩)
  · intro z hz
    linarith [small z hz]
  · exact fun z hz y hy hne => es.trans (labels z hz y hy hne)
  · exact fun x hx y hy hne => es.trans (particles x hx y hy hne)
  · exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · change ε < cap
    linarith [lim.trans (min_le_left ..)]

omit [Fintype B] in
theorem seen_iff (g : Iso E) (x : E) (z : Space) :
    z ∈ seen L a g (L.equivFun x) ↔ x + g (L.equivFun.symm z) ∈ physical L a := by
  change L.equivFun x + matrix L g *ᵥ z ∈ CommonRead.points a ↔
    L.equivFun (x + g (L.equivFun.symm z)) ∈ CommonRead.points a
  rw [matrix_apply, map_add]

namespace Plan
variable {L a} {v : Fin 3 → Space} {t : ℤ} (p : Plan L a v t)
omit [Fintype B]

theorem strictly_inside {z : Space} (hz : z ∈ p.Q) : radius L z < p.R := by
  linarith [p.inset z hz, p.positive]

theorem view_mem {Y : Set Space} (hy : Y ∈ views L a (five v t)) {z : Space}
    (hz : z ∈ Y) (close : radius L z ≤ p.outer) : z ∈ p.Q := by
  obtain ⟨g, x, fit, rfl⟩ := hy
  have root : (0 : Space) ∈ five v t := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hx : L.equivFun.symm x ∈ physical L a := by
    change L.equivFun (L.equivFun.symm x) ∈ CommonRead.points a
    simpa only [LinearEquiv.apply_symm_apply, Matrix.mulVec_zero, add_zero] using fit 0 root
  have he := (seen_iff L a g (L.equivFun.symm x) z).mp
    (by rw [LinearEquiv.apply_symm_apply]; exact hz)
  have hd : difference L a (g (L.equivFun.symm z)) := ⟨_, hx, he⟩
  have hm := p.all_views g ⟨x, fit⟩ _ hd (by rw [g.norm_map]; exact close)
  simpa only [LinearIsometryEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using hm

variable {r : ℝ} {u : Frame E}

def active (r : ℝ) (u : Frame E) : Prop :=
  0 < r ∧ r ≤ p.width ∧ gate (template L v t) r u ≠ 0

theorem close (h : p.active r u) :
    Close p.basis (template L v t) (p.Q.image L.equivFun.symm) p.ε u :=
  (p.window r h.1 h.2.1 u h.2.2).1

theorem placement (h : p.active r u) (inside : ∀ i, u i ∈ physical L a) :
    defect (template L v t) u = 0 ∧ gate (template L v t) r u = 1 ∧
    ∃ g ∈ directions L a (five v t),
      (∀ i, u i = u 0 + g (template L v t i)) ∧
      ∀ z, T p.basis u z = u 0 + g z := by
  obtain ⟨zero, one⟩ := (p.window r h.1 h.2.1 u h.2.2).2 inside
  exact ⟨zero, one, exact_direction L a p.based inside zero⟩

/-- Every true target point in the closed outer ball is predicted by
one of the labels. This holds for every direction, with no filter test. -/
theorem covered (h : p.active r u) (inside : ∀ i, u i ∈ physical L a)
    {x : E} (hx : x ∈ physical L a) (hd : dist x (u 0) ≤ p.outer) :
    ∃ z : p.Q, T p.basis u (L.equivFun.symm z.val) = x := by
  obtain ⟨_, _, g, hg, _, pred⟩ := p.placement h inside
  rw [dist_eq_norm] at hd
  have mem := p.all_views g hg _ (difference_of_points L a (inside 0) hx) hd
  refine ⟨⟨_, mem⟩, ?_⟩
  rw [pred, LinearEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

variable {P : Type} (point : P → E)

def scene (u : Frame E) (point : P → E) : FlatWindows.Scene E P p.Q Entry :=
  indexedScene L p.basis (template L v t) p.Q p.ε p.R p.outer u point

theorem spaced (h : p.active r u) (injective : Function.Injective point)
    (valid : ∀ i, point i ∈ physical L a) : (p.scene u point).Spaced := by
  apply indexed_spaced L (p.close h) p.positive p.radius_pos.le p.collar p.inset p.labels
  intro i j ne
  linarith [p.separation _ (valid i) _ (valid j) (injective.ne ne), p.positive]

theorem missed_distance (h : p.active r u) (inside : ∀ i, u i ∈ physical L a)
    {x : E} (hx : x ∈ physical L a) (z : p.Q)
    (miss : x ≠ T p.basis u (L.equivFun.symm z.val)) :
    3*p.ε ≤ dist x (T p.basis u (L.equivFun.symm z.val)) := by
  obtain ⟨_, _, g, _, _, pred⟩ := p.placement h inside
  by_contra! close
  have hn : dist (T p.basis u (L.equivFun.symm z.val)) (u 0) = radius L z.val := by
    rw [pred, dist_eq_norm, add_sub_cancel_left, g.norm_map, radius]
  have hd : dist x (u 0) ≤ p.outer := by
    have le := dist_triangle x (T p.basis u (L.equivFun.symm z.val)) (u 0)
    linarith [p.inset _ z.property, p.collar]
  obtain ⟨w, hw⟩ := p.covered h inside hx hd
  have ne : w.val ≠ z.val := fun eq => miss (by rw [← hw, eq])
  rw [← hw, pred, pred, dist_add_left, g.isometry.dist_eq] at close
  linarith [p.labels _ w.property _ z.property ne, p.positive]

variable [Fintype P]

theorem penalty_zero (h : p.active r u) (inside : ∀ i, u i ∈ physical L a)
    (inj : Function.Injective point) (valid : ∀ i, point i ∈ physical L a) :
    (p.scene u point).penalty = 0 := by
  apply (FlatWindows.Scene.penalty_zero_iff (p.spaced point h inj valid)).mpr
  constructor
  · intro ij
    exact sub_eq_zero.mpr ((defect_zero_iff _ _).mp (p.placement h inside).1 ij.1 ij.2)
  · intro i hi
    have hd : dist (point i) (u 0) ≤ p.outer := by
      by_contra! far
      exact hi (FlatWindows.vanishes p.radius_pos.le p.collar far.le)
    obtain ⟨z, hz⟩ := p.covered h inside (valid i) hd
    exact ⟨z, hz.symm⟩

theorem occupancy (h : p.active r u) (inside : ∀ i, u i ∈ physical L a)
    (inj : Function.Injective point) (valid : ∀ i, point i ∈ physical L a)
    (all : ∀ x ∈ physical L a, dist x (u 0) ≤ p.outer → ∃ i, point i = x)
    (z : p.Q) : (p.scene u point).occupancy z =
      if T p.basis u (L.equivFun.symm z.val) ∈ physical L a then 1 else 0 := by
  let S := p.scene u point
  have ok := p.spaced point h inj valid
  change S.occupancy z = if S.prediction z ∈ physical L a then 1 else 0
  split
  next hz =>
    have le : dist (S.prediction z) (u 0) + 2*p.ε ≤ p.R := ok.inset z
    obtain ⟨i, hi⟩ := all _ hz (by linarith [p.collar,p.positive])
    have one : S.weight i z = 1 :=
      FlatWindows.Scene.flat ok ((dist_eq_zero.mpr hi).trans_le p.positive.le)
    exact (FlatWindows.Scene.occupancy_eq ok (ne_of_eq_of_ne one one_ne_zero)).trans one
  next hz =>
    apply Finset.sum_eq_zero
    intro i _
    by_contra ne
    have eq : point i = S.prediction z :=
      FlatWindows.Scene.hit_exact ok (p.penalty_zero point h inside inj valid) ne
    exact hz (eq ▸ valid i)

end Plan

/-! ## Exact reads on the actual list of five-point placements -/

variable {L a} {i : B} (s : FiveSystem.Setup L a i)

theorem prepare (initial : Finset Space) (lower : ℝ) {cap : ℝ} (hcap : 0 < cap) :
    ∃ p : Plan L a s.u s.t, initial ⊆ p.Q ∧ lower < p.R ∧ p.ε < cap :=
  choose L a s.independent s.t initial lower hcap

/-- The outer collar can be enumerated, even when the periodic target
has no preferred set of representatives in physical space. -/
theorem enumerate {x : E} (hx : x ∈ physical L a) (r : ℝ) :
    ∃ P : Finset E, ∀ y, y ∈ P ↔ y ∈ physical L a ∧ dist y x ≤ r := by
  have fin : {y | y ∈ physical L a ∧ dist y x ≤ r}.Finite := by
    apply ((physical_differences L a r).image (fun d => x+d)).subset
    rintro y ⟨hy, hd⟩
    exact ⟨y-x, ⟨difference_of_points L a hx hy, by rwa [← dist_eq_norm]⟩,
      add_sub_cancel _ _⟩
  exact ⟨fin.toFinset, fun _ => fin.mem_toFinset⟩

omit [Fintype B] in
theorem view_indicator (j : s.Index) (z : Space) :
    letI := s.coordinateAction
    (if z ∈ seen L a j.val.1 (s.root j) then (1 : ℝ) else 0) =
      CommonRead.view a s.direction s.root j z := by
  let inst := s.coordinateAction
  split
  next hz => exact ((s.view_eq j z).mpr hz).symm
  next hz =>
    have ne := mt (s.view_eq j z).mp hz
    unfold CommonRead.view at ne ⊢
    split <;> simp_all

variable (p : Plan L a s.u s.t)

omit [Fintype B] in
/-- There are no unlisted active placements on the true target. The
assertion applies before selecting the retained orientations. -/
theorem actual_readings {u : Frame E} {r : ℝ} (active : p.active r u)
    (inside : ∀ k, u k ∈ physical L a) {P : Type} [Fintype P] (point : P → E)
    (inj : Function.Injective point) (valid : ∀ j, point j ∈ physical L a)
    (all : ∀ x ∈ physical L a, dist x (u 0) ≤ p.outer → ∃ j, point j = x) :
    letI := s.coordinateAction
    gate (template L s.u s.t) r u = 1 ∧ (p.scene u point).penalty = 0 ∧
    ∃ j : s.Index, RealData.q (s.root j) = RealData.q (L.equivFun (u 0)) ∧
      (∀ k, u k = u 0 + j.val.1 (template L s.u s.t k)) ∧
      ∀ z : p.Q, (p.scene u point).occupancy z = CommonRead.view a s.direction s.root j z.val := by
  let inst := s.coordinateAction
  obtain ⟨_, one, g, _, verts, pred⟩ := p.placement active inside
  have fit : FifthPoint.Fits (CommonRead.points a) s.frame (matrix L g) (L.equivFun (u 0)) := by
    intro z hz
    obtain ⟨k, rfl⟩ := (template_range L s.u s.t z).mp hz
    rw [matrix_apply, LinearEquiv.symm_apply_apply, ← map_add, ← verts]
    exact inside k
  obtain ⟨j, ⟨dir, pos⟩, _⟩ := s.exhaustive g _ fit
  rw [s.direction_inv] at dir
  subst g
  refine ⟨one, p.penalty_zero point active inside inj valid, j, pos, verts, ?_⟩
  intro z
  have eq : seen L a j.val.1 (s.root j) = seen L a j.val.1 (L.equivFun (u 0)) := by
    obtain ⟨k, hk⟩ := (RealData.q_eq _ _).mp pos
    rw [hk, seen_periodic]
  rw [p.occupancy point active inside inj valid all, pred, ← view_indicator, eq]
  simp only [seen_iff]

def placed (j : s.Index) : Frame E :=
  place j.val.1 (L.equivFun.symm (s.root j)) (template L s.u s.t)

omit [Fintype B] in
theorem placed_inside (j : s.Index) (k : Fin 5) : placed s j k ∈ physical L a := by
  let z := L.equivFun (template L s.u s.t k)
  have hh := s.fit j z ((template_range L s.u s.t z).mpr ⟨k, rfl⟩)
  change L.equivFun (L.equivFun.symm (s.root j) + j.val.1 (template L s.u s.t k)) ∈
    CommonRead.points a
  rw [map_add, LinearEquiv.apply_symm_apply]
  unfold z at hh
  rw [matrix_apply, LinearEquiv.symm_apply_apply] at hh
  exact hh

omit [Fintype B] in
theorem placed_gate (j : s.Index) : gate (template L s.u s.t) p.width (placed s j) = 1 := by
  apply gate_one _ _ p.width_pos
  rw [placed, defect_place, (defect_zero_iff _ _).mpr (fun _ _ => rfl)]
  exact sq_nonneg _

omit [Fintype B] in
theorem placed_prediction (j : s.Index) (z : E) :
    T p.basis (placed s j) z = L.equivFun.symm (s.root j) + j.val.1 z := by
  have he : linearPart p.basis (template L s.u s.t) = LinearMap.id := by
    apply p.basis.ext
    intro k
    rw [linearPart, Module.Basis.constr_basis, center, p.based.1, sub_zero, p.based.2]
    rfl
  rw [placed, T_covariant, T, p.based.1, he, LinearMap.id_apply, zero_add]

/-- Each enumerated target placement, retained or rejected, has unit gate,
zero geometric penalty, and exactly the orbit's Boolean readout vector. -/
theorem placed_reference (j : s.Index) :
    letI := s.coordinateAction
    ∃ P : Finset E,
      (∀ y, y ∈ P ↔ y ∈ physical L a ∧ dist y (placed s j 0) ≤ p.outer) ∧
      gate (template L s.u s.t) p.width (placed s j) = 1 ∧
      (p.scene (placed s j) (fun y : P => y.val)).Spaced ∧
      (p.scene (placed s j) (fun y : P => y.val)).penalty = 0 ∧
      ∀ z : p.Q, (p.scene (placed s j) (fun y : P => y.val)).occupancy z =
        CommonRead.view a s.direction s.root j z.val := by
  let inst := s.coordinateAction
  obtain ⟨P, hp⟩ := enumerate (placed_inside s j 0) p.outer
  let point : P → E := fun y => y.val
  have active : p.active p.width (placed s j) :=
    ⟨p.width_pos, le_rfl, ne_of_eq_of_ne (placed_gate s p j) one_ne_zero⟩
  have valid (y : P) : point y ∈ physical L a := ((hp _).mp y.property).1
  have all (x : E) (hx : x ∈ physical L a) (hd : dist x (placed s j 0) ≤ p.outer) :
      ∃ y : P, point y = x := ⟨⟨x, (hp x).mpr ⟨hx, hd⟩⟩, rfl⟩
  refine ⟨P, hp, placed_gate s p j, p.spaced point active Subtype.val_injective valid,
    p.penalty_zero point active (placed_inside s j) Subtype.val_injective valid, ?_⟩
  intro z
  rw [p.occupancy point active (placed_inside s j) Subtype.val_injective valid all,
    placed_prediction, ← view_indicator]
  have eq := seen_iff L a j.val.1 (L.equivFun.symm (s.root j)) z.val
  rw [LinearEquiv.apply_symm_apply] at eq
  simp only [eq]

end
end PairLab.Template
