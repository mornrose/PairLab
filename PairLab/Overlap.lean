module

public import PairLab.Slots
public import PairLab.Ledger
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
Propagation in coordinates of a placed period basis. The patch radius is
measured in the physical norm, including for an oblique lattice. Detecting
the adjacent frame uses only its vertices and the orientation polynomial's
finite set of query sites. It never requires the next whole ball to fit.
-/
namespace PairLab.Overlap
open Geometry Ledger RealData PairStabilizer LocalModel
open scoped Classical
noncomputable section

def center (a : Address) : Space := embed ![a.1, a.2.1, a.2.2]

theorem center_zero : center 0 = 0 := by
  funext i
  fin_cases i <;> simp [center, embed]

theorem center_q (a : Address) : q (center a) = 0 :=
  (q_zero_iff _).mpr ⟨_, rfl⟩

def move (a c : Address) (x : Space) := x + (center c - center a)

theorem move_q (a c : Address) (x : Space) : q (move a c x) = q x := by
  rw [move, map_add, map_sub, center_q, center_q, sub_zero, add_zero]

theorem step_norm {a c : Address} (h : Step a c) : ‖center c - center a‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  cases h <;> fin_cases i <;> simp [center, embed]

theorem floor_center (x : Space) : ∃ a : Address, ‖x - center a‖ ≤ 1 := by
  let a : Address := (⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋)
  have coord (i : Fin 3) : center a i = (⌊x i⌋ : ℝ) := by fin_cases i <;> rfl
  refine ⟨a, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
  rw [Pi.sub_apply, coord, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith only [Int.lt_floor_add_one (x i)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Module.Basis (Fin 3) ℝ E)

def patch (R : ℝ) (a : Address) : Set Space :=
  {x | ‖L.equivFun.symm (x - center a)‖ ≤ R}

def radius (W Q : Finset Space) : ℝ :=
  ‖L.equivFunL.symm.toContinuousLinearMap‖ + ∑ z ∈ W ∪ Q, ‖L.equivFun.symm z‖

variable {W Q : Finset Space} {R : ℝ}

theorem bound {x : Space} (hx : ‖x‖ ≤ 1) :
    ‖L.equivFun.symm x‖ ≤ ‖L.equivFunL.symm.toContinuousLinearMap‖ :=
  (L.equivFunL.symm.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx)

theorem cover (hR : radius L W Q ≤ R) (x : Space) : ∃ a, x ∈ patch L R a := by
  obtain ⟨a, ha⟩ := floor_center x
  exact ⟨a, (bound L ha).trans ((le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hR)⟩

theorem translated_inside (hR : radius L W Q ≤ R) {a c : Address}
    (h : ‖center c - center a‖ ≤ 1) {z : Space} (hz : z ∈ W ∪ Q) :
    center c + z ∈ patch L R a := by
  change ‖L.equivFun.symm (center c + z - center a)‖ ≤ R
  rw [add_sub_right_comm, map_add]
  exact (norm_add_le _ _).trans ((add_le_add (bound L h)
    (Finset.single_le_sum (f := fun y => ‖L.equivFun.symm y‖)
      (fun _ _ => norm_nonneg _) hz)).trans hR)

def inspection (Q : Finset Space) (a : Address) : Set Space :=
  (fun z => center a + z) '' (Q : Set Space)

theorem inside (hR : radius L W Q ≤ R) (a : Address) :
    inspection Q a ⊆ patch L R a := by
  rintro _ ⟨z, hz, rfl⟩
  exact translated_inside L hR (by simp) (Finset.mem_union_right _ hz)

theorem next_inside (hR : radius L W Q ≤ R) {a c : Address} (h : Step a c) :
    inspection Q c ⊆ patch L R a := by
  rintro _ ⟨z, hz, rfl⟩
  exact translated_inside L hR (step_norm h) (Finset.mem_union_right _ hz)

/-- A positive margin also includes all particles contributing to a
compactly supported occupancy window at a neighboring inspection site. -/
theorem next_margin {δ : ℝ} (hR : radius L W Q + δ ≤ R) {a c : Address}
    (h : Step a c) {x z : Space} (hz : z ∈ Q)
    (near : ‖L.equivFun.symm (x - (center c + z))‖ ≤ δ) : x ∈ patch L R a := by
  have hz' : ‖L.equivFun.symm (center c + z - center a)‖ ≤ radius L W Q :=
    translated_inside L le_rfl (step_norm h) (Finset.mem_union_right _ hz)
  change ‖L.equivFun.symm (x - center a)‖ ≤ R
  rw [show x - center a = (center c + z - center a) + (x - (center c + z)) by abel,
    map_add]
  exact (norm_add_le _ _).trans ((add_le_add hz' near).trans hR)

variable {B G : Type} [Fintype B] [Group G] [DistribMulAction G Space]
  (a : B → Space)

def carrier : Set Space := {x | q x ∈ differences (b a)}

/-- All admissible prediction sites in a ball form a finite set even
when the input representatives have irrational coordinates. -/
theorem finite_predictions (R : ℝ) :
    {z ∈ carrier a | ‖L.equivFun.symm z‖ ≤ R}.Finite := by
  let f := L.equivFunL.toContinuousLinearMap
  have coverX (x : Space) (hx : x ∈ CommonRead.points a) :
      ∃ y ∈ Set.range a, ∃ r : Lattice, x = y + embed r := by
    obtain ⟨i, r, hr⟩ := hx
    exact ⟨a i, Set.mem_range_self _, r, hr⟩
  apply (FifthPoint.bounded_differences (Set.finite_range a) coverX (‖f‖ * R)).subset
  rintro z ⟨hz, hr⟩
  obtain ⟨i,j,he⟩ := (mem_differences _).mp hz
  constructor
  · refine ⟨a i, (point_iff a _).mpr ⟨i,rfl⟩, (point_iff a _).mpr ⟨j,?_⟩⟩
    rw [map_add]
    exact he
  · intro i
    have hz' : f (L.equivFun.symm z) = z := L.equivFun.apply_symm_apply z
    have hc := (norm_le_pi_norm (f (L.equivFun.symm z)) i).trans
      ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg f)))
    rwa [hz', Real.norm_eq_abs] at hc

def Representatives (W : Finset Space) : Prop :=
  ∀ x ∈ carrier a, ∃ w ∈ W, q x = q w

theorem anchors : Representatives a (Periodic.anchors a) := by
  intro x hx
  let w : differences (b a) := ⟨q x, hx⟩
  exact ⟨lift (liftable a) w, Finset.mem_image_of_mem _ (Finset.mem_univ w),
    (lift_eq (liftable a) w).symm⟩

theorem overlap (reps : Representatives a W) (hR : radius L W Q ≤ R)
    {j k : Address} (h : Step j k) :
    ∃ U : Finset Space, (∀ y ∈ U, y ∈ patch L R j ∧ y ∈ patch L R k) ∧
      ∀ x ∈ carrier a, ∃ y ∈ U, q x = q y := by
  refine ⟨W.image (fun z => center k + z), ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hu : z ∈ W ∪ Q := Finset.mem_union_left _ hz
    exact ⟨translated_inside L hR (step_norm h) hu, translated_inside L hR (by simp) hu⟩
  · intro x hx
    obtain ⟨z, hz, he⟩ := reps x hx
    exact ⟨_, Finset.mem_image_of_mem _ hz, by rw [map_add, center_q, zero_add]; exact he⟩

/-! ## The periodic extensions selected on the finite occupancy table -/

abbrev Pose (G : Type) [Group G] [DistribMulAction G Space] (a : B → Space) :=
  J G q (b a) × B

def model (s : Pose G a) : Pattern Space :=
  fun x => decide (matchesAt a q s.1.val s.2 x)

theorem model_eq (s : Pose G a) {x y : Space} (he : q x = q y) :
    model a s x = model a s y := by
  apply Bool.eq_iff_iff.mpr
  rw [model, model, decide_eq_true_eq, decide_eq_true_eq]
  simp only [matchesAt, he]

theorem model_period (s : Pose G a) (j : Address) (x : Space) :
    model a s (center j + x) = model a s x :=
  model_eq a s (by rw [map_add, center_q, zero_add])

theorem model_outside (s : Pose G a) {x : Space} (hx : x ∉ carrier a) :
    model a s x = false := by
  apply decide_eq_false
  rintro ⟨i, he⟩
  apply hx
  change q x ∈ differences (b a)
  rw [he, moves_difference s.1, map_sub]
  exact (delta (b a) s.2 i).property

theorem model_iff (full : Full (b a)) (s : Pose G a) (x : Space) :
    model a s x = true ↔ s.1.val⁻¹ • x + a s.2 ∈ CommonRead.points a := by
  rw [model, decide_eq_true_eq, matchesAt, point_iff]
  apply exists_congr
  intro i
  simpa only [smul_inv_smul, b_apply, map_sub, map_add, eq_sub_iff_add_eq] using
    quotient_eq full s.1 (s.1.val⁻¹ • x) (a i - a s.2)

/-- A correct local selector table chooses exactly one periodic pattern
up to possible redundant labels, on all the inspected sites. -/
theorem view_iff (G : Type) [Group G] [DistribMulAction G Space]
    (Q : Finset Space) (C : Pattern Space) :
    View G q (b a) a Q (fun x => if C x then 1 else 0) ↔
      ∃ s : Pose G a, ∀ x ∈ Q, C x = model a s x := by
  constructor
  · rintro ⟨g,i,h⟩
    refine ⟨(g,i), fun x hx => ?_⟩
    have he := h x hx
    cases hc : C x <;> simp [hc] at he <;> simp [model, he]
  · rintro ⟨⟨g,i⟩,h⟩
    exact ⟨g,i,fun x hx => by simp [h x hx, model]⟩

/-! ## Detect a frame from its vertices and its orientation queries -/

variable (V : Finset Space) (P : Degree.Poly Space)

def queries := V ∪ WindowInputs.used P

def detect (j : Address) (C : Pattern Space) : Prop :=
  (∀ x ∈ V, C (center j + x) = true) ∧
    MvPolynomial.eval (fun x => if C (center j + x) then (1 : ℝ) else 0) P ≠ 0

theorem reads (j : Address) (C D : Pattern Space)
    (h : ∀ y ∈ inspection (queries V P) j, C y = D y) :
    detect V P j C ↔ detect V P j D := by
  have he (x : Space) (hx : x ∈ queries V P) : C (center j + x) = D (center j + x) :=
    h _ ⟨x, hx, rfl⟩
  apply and_congr
  · exact forall_congr' fun x => forall_congr' fun hx => by
      rw [he x (Finset.mem_union_left _ hx)]
  · exact not_congr (congrArg (· = 0) (WindowInputs.eval_agree P
      (fun x hx => by rw [he x (Finset.mem_union_right _ hx)])) |>.to_iff)

theorem covariance (j k : Address) (C : Pattern Space) :
    detect V P j (C ∘ move j k) ↔ detect V P k C := by
  have he (x : Space) : move j k (center j + x) = center k + x := by
    unfold move
    abel
  simp only [detect, Function.comp_apply, he]

variable {F U : Type}

def atlas (R : ℝ) (placed : Address → F → Prop) (label : Address → F → Pose G a) :
    Atlas F Space where
  patch := patch L R
  inspection := inspection (queries V P)
  detect := detect V P
  placed := placed
  view j f := model a (label j f)
  shift := move
  sameClass x y := q x = q y
  carrier := carrier a

/-- Express local agreement with the root of a patch subtracted. -/
def accurate (R : ℝ) (j : Address) (C : Pattern Space) (s : Pose G a) : Prop :=
  ∀ x, ‖L.equivFun.symm x‖ ≤ R → C (center j + x) = model a s x

/-- At zero geometric penalty the finite occupancy table determines
the entire ball. Only the prediction sites in the ball need coverage.
The physical map T accommodates the chosen placement of the frame. -/
theorem accurate_scene (G : Type) [Group G] [DistribMulAction G Space]
    {Y K : Type} [Fintype Y] [Fintype K] (S : FlatWindows.Scene E Y Q K)
    (ok : S.Spaced) (zero : S.penalty = 0) (rad : R ≤ S.R)
    (coverQ : ∀ x ∈ carrier a, ‖L.equivFun.symm x‖ ≤ R → x ∈ Q)
    (T : E ≃ₗᵢ[ℝ] E)
    (pred : ∀ z : Q, S.prediction z = S.root + T (L.equivFun.symm z.val))
    (j : Address) (C : Pattern Space)
    (particles : ∀ x, ‖L.equivFun.symm x‖ ≤ R →
      (C (center j + x) = true ↔ ∃ y, S.point y = S.root + T (L.equivFun.symm x)))
    (passed : View G q (b a) a Q (Periodic.raw S)) :
    ∃ s : Pose G a, accurate L a R j C s := by
  obtain ⟨g,i,h⟩ := passed
  let s : Pose G a := (g,i)
  have test (z : Q) : S.occupancy z = 1 ↔ model a s z.val = true := by
    rw [← Periodic.on_query, h z.val z.property, model, decide_eq_true_eq]
  refine ⟨s, fun x hx => ?_⟩
  have inside : dist (S.root + T (L.equivFun.symm x)) S.root ≤ S.R := by
    rw [dist_eq_norm, add_sub_cancel_left, T.norm_map]
    exact hx.trans rad
  apply Bool.eq_iff_iff.mpr
  rw [particles x hx, FlatWindows.Scene.exact_patch ok zero _ inside]
  constructor
  · rintro ⟨z,hz,ho⟩
    rw [pred] at hz
    have he := L.equivFun.symm.injective (T.injective (add_left_cancel hz))
    exact he ▸ (test z).mp ho
  · intro hm
    have hc : x ∈ carrier a := by
      by_contra hn
      exact Bool.false_ne_true ((model_outside a s hn).symm.trans hm)
    let z : Q := ⟨x, coverQ x hc hx⟩
    exact ⟨z, pred z, (test z).mpr hm⟩

theorem on_patch {j : Address} {C : Pattern Space} {s : Pose G a}
    (h : accurate L a R j C s) (y : Space) (hy : y ∈ patch L R j) :
    C y = model a s y := by
  have he := h (y - center j) hy
  rw [add_sub_cancel] at he
  exact he.trans (model_eq a s (by rw [map_sub, center_q, sub_zero]))

/-- All geometric, periodicity, and detector fields of the ledger atlas
follow from the basis and the radius. The two remaining inputs link the
ledger's frames to the physical detector and its zero-penalty patches. -/
theorem local_geometry (reps : Representatives a W) (hR : radius L W (queries V P) ≤ R)
    (K : Ledger.Cell F U) (C : Pattern Space)
    (placed : Address → F → Prop) (label : Address → F → Pose G a)
    (activation : ∀ j, detect V P j C ↔ ∃ f, placed j f ∧ K.active f)
    (correct : ∀ j f, placed j f → K.Accurate f → accurate L a R j C (label j f)) :
    (atlas L a V P R placed label).LocalGeometry K C where
  detects := activation
  reads := reads V P
  inside := inside L hR
  next_inside _ _ h := next_inside L hR h
  covariance j k _ := covariance V P j k
  shift_class j k _ := move_q j k
  on_patch j f hf := on_patch L a (correct j f hf.1 hf.2)
  periodic j f _ _ _ h := model_eq a (label j f) h
  outside j f _ _ h := model_outside a (label j f) h
  overlap _ _ h := overlap L a reps hR h
  cover := cover L hR

theorem ledger_global [Fintype F] [Fintype U] [DecidableEq U]
    (reps : Representatives a W) (hR : radius L W (queries V P) ≤ R)
    (K : Ledger.Cell F U) (localOK : K.Local) (zero : K.energy = 0) (C : Pattern Space)
    (placed : Address → F → Prop) (label : Address → F → Pose G a)
    (activation : ∀ j, detect V P j C ↔ ∃ f, placed j f ∧ K.active f)
    (correct : ∀ j f, placed j f → K.Accurate f → accurate L a R j C (label j f))
    (f : F) (placed₀ : placed 0 f) (accurate₀ : K.Accurate f) :
    C = model a (label 0 f) :=
  Ledger.Atlas.global_view (local_geometry L a V P reps hR K C placed label activation correct)
    localOK zero (f₀ := f) ⟨placed₀, accurate₀⟩

/-! ## Propagation without preassigned neighboring frame labels -/

theorem adjacent (reps : Representatives a W) (hR : radius L W Q ≤ R)
    {j k : Address} (h : Step j k) {C : Pattern Space} {s t : Pose G a}
    (hj : accurate L a R j C s) (hk : accurate L a R k C t) :
    model a s = model a t := by
  obtain ⟨U, both, lift⟩ := overlap L a reps hR h
  funext x
  by_cases hx : x ∈ carrier a
  · obtain ⟨y, hy, he⟩ := lift x hx
    rw [model_eq a s he, model_eq a t he,
      ← on_patch L a hj y (both y hy).1, ← on_patch L a hk y (both y hy).2]
  · rw [model_outside a s hx, model_outside a t hx]

theorem activate_next (hR : radius L W (queries V P) ≤ R)
    {j k : Address} (h : Step j k) {C : Pattern Space} {s : Pose G a}
    (active : detect V P j C) (good : accurate L a R j C s) : detect V P k C := by
  have fixed : model a s ∘ move j k = model a s :=
    funext fun x => model_eq a s (move_q j k x)
  have hj : detect V P j (model a s) := (reads V P j C _ (fun x hx =>
    on_patch L a good x (inside L hR j hx))).mp active
  have hk : detect V P k (model a s) := (covariance V P j k _).mp (by rw [fixed]; exact hj)
  exact (reads V P k C _ (fun x hx =>
    on_patch L a good x (next_inside L hR h hx))).mpr hk

/-- It is enough for each newly detected frame to match some admissible
extension. There is no hypothesis that consecutive choices agree, or
that any target translation is already a period of the candidate. -/
theorem propagate (G : Type) [Group G] [DistribMulAction G Space]
    (reps : Representatives a W) (hR : radius L W (queries V P) ≤ R)
    (C : Pattern Space) (start : detect V P 0 C)
    (correct : ∀ j, detect V P j C → ∃ s : Pose G a, accurate L a R j C s) :
    ∃ s : Pose G a, C = model a s := by
  obtain ⟨s, hs⟩ := correct 0 start
  have all : ∀ j, detect V P j C ∧ ∃ t : Pose G a,
      accurate L a R j C t ∧ model a t = model a s := by
    refine propagate_axes _ ⟨start, s, hs, rfl⟩ ?_
    rintro j k h ⟨hj,t,ht,eq⟩
    have hk := activate_next L a V P hR h hj ht
    obtain ⟨u,hu⟩ := correct k hk
    exact ⟨hk, u, hu, (adjacent L a reps hR h ht hu).symm.trans eq⟩
  refine ⟨s, ?_⟩
  funext x
  obtain ⟨j, hx⟩ := cover L hR x
  obtain ⟨_, t, ht, eq⟩ := all j
  exact (on_patch L a ht x hx).trans (congrFun eq x)

theorem global_target (G : Type) [Group G] [DistribMulAction G Space]
    (full : Full (b a)) (hR : radius L (Periodic.anchors a) (queries V P) ≤ R)
    (C : Pattern Space) (start : detect V P 0 C)
    (correct : ∀ j, detect V P j C → ∃ s : Pose G a, accurate L a R j C s) :
    ∃ (g : J G q (b a)) (i : B), ∀ z : Space,
      C (g.val • (z - a i)) = true ↔ z ∈ CommonRead.points a := by
  obtain ⟨⟨g, i⟩, rfl⟩ := propagate L a V P G (anchors a) hR C start correct
  refine ⟨g, i, fun z => ?_⟩
  rw [model_iff a full]
  simp only [inv_smul_smul, sub_add_cancel]

/-- Pull the candidate into coordinates of the starting frame, allowing
an arbitrary physical orientation and origin. -/
def readPhysical (T : E ≃ₗᵢ[ℝ] E) (t : E) (C : Pattern E) : Pattern Space :=
  fun x => C (t + T (L.equivFun.symm x))

theorem congruent (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (compat : ∀ (g : G) x, L.equivFun.symm (g • x) = ρ g (L.equivFun.symm x))
    (full : Full (b a)) (hR : radius L (Periodic.anchors a) (queries V P) ≤ R)
    (T : E ≃ₗᵢ[ℝ] E) (t : E) (C : Pattern E)
    (start : detect V P 0 (readPhysical L T t C))
    (correct : ∀ j, detect V P j (readPhysical L T t C) →
      ∃ s : Pose G a, accurate L a R j (readPhysical L T t C) s) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (u : E), ∀ y : E,
      C (u + O y) = true ↔ L.equivFun y ∈ CommonRead.points a := by
  obtain ⟨g,i,h⟩ := global_target L a V P G full hR _ start correct
  refine ⟨(ρ g.val).trans T, t - T (ρ g.val (L.equivFun.symm (a i))), fun y => ?_⟩
  have he := h (L.equivFun y)
  rw [readPhysical, compat, map_sub, LinearEquiv.symm_apply_apply, map_sub, map_sub] at he
  rw [← he]
  change (C (_ + T (ρ g.val y)) = true) ↔ _
  rw [sub_add_eq_add_sub, add_sub_assoc]

end
end PairLab.Overlap
