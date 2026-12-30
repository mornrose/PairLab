module

public import PairLab.FrameMatrix
public import PairLab.FlatWindows
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
Smooth five-point frame gates in a real inner product space. The
interpolating map uses the first four vertices only, but the comparison
of squared distance tables tests every vertex, including the fifth.
-/

namespace PairLab.FrameWindow
open scoped Classical InnerProductSpace ContDiff
noncomputable section

abbrev Frame (E : Type*) := Fin 5 → E
abbrev Entry := Fin 5 × Fin 5
def axis (i : Fin 3) : Fin 5 := i.succ.castSucc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (b : Module.Basis (Fin 3) ℝ E) (F u : Frame E)

def Based : Prop := F 0 = 0 ∧ ∀ i, F (axis i) = b i

def center (u : Frame E) : Frame E := fun i => u i - u 0

def linearPart (u : Frame E) : E →ₗ[ℝ] E :=
  b.constr ℝ (fun i => center u (axis i))

def T (u : Frame E) (v : E) : E := u 0 + linearPart b u v

theorem linearPart_apply (v : E) :
    linearPart b u v = ∑ i, (b.equivFun v i) • center u (axis i) :=
  b.constr_apply_fintype ℝ _ _

theorem T_apply (v : E) :
    T b u v = u 0 + ∑ i, (b.equivFun v i) • (u (axis i) - u 0) := by
  rw [T, linearPart_apply]
  rfl

theorem T_zero : T b u 0 = u 0 := by simp [T]

theorem T_basis (i : Fin 3) : T b u (b i) = u (axis i) := by
  rw [T, linearPart, Module.Basis.constr_basis]
  exact add_sub_cancel _ _

omit [InnerProductSpace ℝ E] in
theorem center_twice : center (center u) = center u := by
  funext i
  simp [center]

theorem linearPart_center : linearPart b (center u) = linearPart b u := by
  simp only [linearPart, center_twice]

theorem linearPart_smooth (v : E) :
    ContDiff ℝ ∞ (fun u : Frame E => linearPart b u v) := by
  simp only [linearPart_apply]
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ _ (axis i)).sub (contDiff_apply ℝ _ 0)).const_smul _

theorem T_smooth (v : E) : ContDiff ℝ ∞ (fun u : Frame E => T b u v) :=
  (contDiff_apply ℝ _ 0).add (linearPart_smooth b v)

theorem T_joint : ContDiff ℝ ∞ (fun p : Frame E × E => T b p.1 p.2) := by
  simp only [T_apply]
  apply ContDiff.add
  · exact (contDiff_apply ℝ _ 0).comp contDiff_fst
  · apply ContDiff.sum
    intro i _
    have hc : ContDiff ℝ ∞ (fun p : Frame E × E => b.equivFun p.2 i) :=
      (contDiff_apply ℝ _ i).comp (b.equivFunL.contDiff.comp contDiff_snd)
    exact hc.smul (((contDiff_apply ℝ _ (axis i)).comp contDiff_fst).sub
      ((contDiff_apply ℝ _ 0).comp contDiff_fst))

def place (g : E ≃ₗᵢ[ℝ] E) (t : E) (u : Frame E) : Frame E := fun i => t + g (u i)

theorem center_place (g : E ≃ₗᵢ[ℝ] E) (t : E) (i : Fin 5) :
    center (place g t u) i = g (center u i) := by
  rw [center, place, place, add_sub_add_left_eq_sub, center, map_sub]

theorem T_covariant (g : E ≃ₗᵢ[ℝ] E) (t v : E) :
    T b (place g t u) v = t + g (T b u v) := by
  simp only [T, linearPart_apply, map_add, map_sum, map_smul, place, add_assoc,
    center, add_sub_add_left_eq_sub, map_sub]

/-! ## The full squared-distance table and a smooth gate -/

def residual (F u : Frame E) (ij : Entry) : ℝ :=
  ‖u ij.1 - u ij.2‖ ^ 2 - ‖F ij.1 - F ij.2‖ ^ 2

def defect (F u : Frame E) : ℝ := ∑ ij, residual F u ij ^ 2

def gate (F : Frame E) (r : ℝ) (u : Frame E) : ℝ :=
  FlatWindows.cutoff (r/2) r (defect F u)

theorem residual_smooth (ij : Entry) :
    ContDiff ℝ ∞ (fun u : Frame E => residual F u ij) := by
  have h : ContDiff ℝ ∞ (fun u : Frame E => u ij.1 - u ij.2) :=
    (contDiff_apply ℝ _ ij.1).sub (contDiff_apply ℝ _ ij.2)
  exact (h.norm_sq ℝ).sub contDiff_const

theorem defect_smooth : ContDiff ℝ ∞ (defect F) :=
  ContDiff.sum fun ij _ => (residual_smooth F ij).pow 2

theorem gate_smooth (r : ℝ) : ContDiff ℝ ∞ (gate F r) :=
  (FlatWindows.cutoff_smooth (r/2) r).comp (defect_smooth F)

section
omit [InnerProductSpace ℝ E]

theorem gate_bounds (r : ℝ) : 0 ≤ gate F r u ∧ gate F r u ≤ 1 :=
  FlatWindows.cutoff_bounds ..

theorem gate_one {r : ℝ} (hr : 0 < r) (h : defect F u ≤ (r/2)^2) :
    gate F r u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (show 0 < r^2 - (r/2)^2 by nlinarith)]
  linarith

theorem gate_support {r : ℝ} (_hr : 0 < r) (h : gate F r u ≠ 0) :
    defect F u < r^2 := by
  by_contra! hfar
  exact h (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfar) (by nlinarith)))

theorem gate_off {r : ℝ} (hr : 0 < r) (h : r^2 ≤ defect F u) : gate F r u = 0 :=
  by_contra fun hn => h.not_gt (gate_support F u hr hn)

theorem defect_nonneg : 0 ≤ defect F u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residual_le (ij : Entry) : residual F u ij ^ 2 ≤ defect F u :=
  Finset.single_le_sum (f := fun a => residual F u a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ ij)

theorem defect_zero_iff :
    defect F u = 0 ↔ ∀ i j, ‖u i - u j‖^2 = ‖F i - F j‖^2 := by
  constructor
  · intro h i j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((residual_le F u (i,j)).trans_eq h) (sq_nonneg _)))
  · intro h
    simp [defect, residual, h]

theorem defect_center : defect F (center u) = defect F u := by
  simp only [defect, residual, center, sub_sub_sub_cancel_right]

end

theorem defect_place (g : E ≃ₗᵢ[ℝ] E) (t : E) :
    defect F (place g t u) = defect F u := by
  simp only [defect, residual, place, add_sub_add_left_eq_sub, ← map_sub,
    LinearIsometryEquiv.norm_map]

theorem gate_invariant (r : ℝ) (g : E ≃ₗᵢ[ℝ] E) (t : E) :
    gate F r (place g t u) = gate F r u := by rw [gate, gate, defect_place]

/-! ## Exact interpolation and rigidity -/

variable {b F u}

theorem gram (base : Based b F) (h : defect F u = 0) (i j : Fin 5) :
    ⟪center u i, center u j⟫_ℝ = ⟪F i, F j⟫_ℝ := by
  have hd := (defect_zero_iff F u).mp h
  have norm (k) : ‖center u k‖ ^ 2 = ‖F k‖ ^ 2 := by
    simpa only [center, base.1, sub_zero] using hd k 0
  have eq : ‖center u i - center u j‖^2 = ‖F i - F j‖^2 := by
    simpa only [center, sub_sub_sub_cancel_right] using hd i j
  rw [norm_sub_sq_real, norm_sub_sq_real, norm, norm] at eq
  linarith

theorem inner_vertex (base : Based b F) (h : defect F u = 0) (v : E) (j : Fin 5) :
    ⟪linearPart b u v, center u j⟫_ℝ = ⟪v, F j⟫_ℝ := by
  conv_rhs => lhs; rw [← b.sum_repr v]
  rw [linearPart_apply, sum_inner, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_left, gram base h, base.2 i]
  rfl

theorem inner_all (base : Based b F) (h : defect F u = 0) (v w : E) :
    ⟪linearPart b u v, linearPart b u w⟫_ℝ = ⟪v, w⟫_ℝ := by
  conv_rhs => rhs; rw [← b.sum_repr w]
  rw [linearPart_apply b u w, inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right, real_inner_smul_right, inner_vertex base h, base.2 i]
  rfl

theorem exact_vertex (base : Based b F) (h : defect F u = 0) (j : Fin 5) :
    linearPart b u (F j) = center u j := by
  have he : ‖linearPart b u (F j) - center u j‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_all base h, inner_vertex base h, gram base h]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

/-- One isometry realizes all five vertices and simultaneously predicts
every reference point, with the given root as translation. -/
theorem exact_placement (base : Based b F) (h : defect F u = 0) :
    ∃ g : E ≃ₗᵢ[ℝ] E, (∀ i, u i = u 0 + g (F i)) ∧
      ∀ v, T b u v = u 0 + g v := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let g := ((linearPart b u).isometryOfInner (inner_all base h)).toLinearIsometryEquiv rfl
  refine ⟨g, ?_, fun _ => rfl⟩
  intro i
  change u i = u 0 + linearPart b u (F i)
  rw [exact_vertex base h, center, add_sub_cancel]

/-! ## A uniform tolerance on finite windows -/

def Close (b : Module.Basis (Fin 3) ℝ E) (F : Frame E) (Q : Finset E)
    (ε : ℝ) (u : Frame E) : Prop :=
  ∃ g : E ≃ₗᵢ[ℝ] E, (∀ i, dist (center u i) (g (F i)) < ε) ∧
    ∀ v ∈ Q, dist (linearPart b u v) (g v) < ε

theorem close_open (b : Module.Basis (Fin 3) ℝ E) (F : Frame E) (Q : Finset E) (ε : ℝ) :
    IsOpen {u | Close b F Q ε u} := by
  simp only [Close, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  apply isOpen_iUnion
  intro g
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    have hc : Continuous (fun u : Frame E => center u i) :=
      (continuous_apply i).sub (continuous_apply 0)
    exact isOpen_lt (hc.dist continuous_const) continuous_const
  · apply isOpen_biInter_finset
    intro v _
    exact isOpen_lt ((linearPart_smooth b v).continuous.dist continuous_const) continuous_const

theorem close_exact (base : Based b F) (h : defect F u = 0) (Q : Finset E)
    {ε : ℝ} (hp : 0 < ε) : Close b F Q ε u := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let g := ((linearPart b u).isometryOfInner (inner_all base h)).toLinearIsometryEquiv rfl
  refine ⟨g, ?_, ?_⟩
  · intro i
    change dist (center u i) (linearPart b u (F i)) < ε
    rw [exact_vertex base h, dist_self]
    exact hp
  · intro v _
    exact (dist_self (g v)).trans_lt hp

theorem Close.placement {Q : Finset E} {ε : ℝ} (h : Close b F Q ε u) :
    ∃ g : E ≃ₗᵢ[ℝ] E, (∀ i, dist (u i) (u 0 + g (F i)) < ε) ∧
      ∀ v ∈ Q, dist (T b u v) (u 0 + g v) < ε := by
  obtain ⟨g, hv, hp⟩ := h
  refine ⟨g, ?_, ?_⟩
  · intro i
    simpa only [dist_eq_norm, center, sub_add_eq_sub_sub] using hv i
  · intro v hm
    rw [T, dist_add_left]
    exact hp v hm

omit [InnerProductSpace ℝ E] in
theorem center_bound (h : defect F u < 1) (i : Fin 5) :
    ‖center u i‖ ≤ ‖F i - F 0‖ + 1 := by
  have he : (‖center u i‖ ^ 2 - ‖F i - F 0‖ ^ 2)^2 < 1 :=
    (residual_le F u (i,0)).trans_lt h
  have diff : ‖center u i‖^2 - ‖F i - F 0‖^2 < 1 :=
    lt_of_not_ge fun hge => he.not_ge (one_le_pow₀ hge)
  nlinarith [norm_nonneg (F i - F 0)]

/-- Compactness is used only after centering: arbitrary translations of
the input need no bound. A positive minimum on the closed bad set gives
one tolerance for all moving frames. -/
theorem uniform_close (base : Based b F) (Q : Finset E) {ε : ℝ} (hp : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u : Frame E, defect F u < δ → Close b F Q ε u := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let K := {v : Frame E | ∀ i, v i ∈ Metric.closedBall 0 (‖F i - F 0‖ + 1)}
  have compact : IsCompact K :=
    isCompact_pi_infinite fun i => isCompact_closedBall 0 (‖F i - F 0‖ + 1)
  let bad := K ∩ {u | Close b F Q ε u}ᶜ
  have closed : IsCompact bad := compact.inter_right (close_open b F Q ε).isClosed_compl
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ bad, m ≤ defect F v := by
    rcases bad.eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨v, hv, low⟩ := closed.exists_isMinOn hn (defect_smooth F).continuous.continuousOn
    have pos : 0 < defect F v := lt_of_le_of_ne (defect_nonneg F v)
      (fun eq => hv.2 (close_exact base eq.symm Q hp))
    exact ⟨_, pos, fun z hz => low hz⟩
  refine ⟨min 1 m, lt_min one_pos hm, min_le_left .., ?_⟩
  intro u hu
  have mem : center u ∈ K := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact center_bound (hu.trans_le (min_le_left ..)) i
  have good : Close b F Q ε (center u) := by
    by_contra h
    have he := hmin _ ⟨mem, h⟩
    rw [defect_center] at he
    exact (hu.trans_le (min_le_right ..)).not_ge he
  simpa only [Close, center_twice, linearPart_center] using good

theorem approximate (base : Based b F) (Q : Finset E) {ε : ℝ} (hp : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Frame E, defect F u < δ →
      ∃ g : E ≃ₗᵢ[ℝ] E, (∀ i, dist (u i) (u 0 + g (F i)) < ε) ∧
        ∀ v ∈ Q, dist (T b u v) (u 0 + g v) < ε := by
  obtain ⟨δ, hd, _, h⟩ := uniform_close base Q hp
  exact ⟨δ, hd, fun u hu => (h u hu).placement⟩

theorem choose_gate (base : Based b F) (Q : Finset E) {ε : ℝ} (hp : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      ContDiff ℝ ∞ (gate F s) ∧
      (∀ u, 0 ≤ gate F s u ∧ gate F s u ≤ 1) ∧
      (∀ u, defect F u ≤ (s/2)^2 → gate F s u = 1) ∧
      ∀ u, gate F s u ≠ 0 → Close b F Q ε u := by
  obtain ⟨δ, hd, h1, near⟩ := uniform_close base Q hp
  refine ⟨δ, hd, h1, fun s hs le =>
    ⟨gate_smooth F s, fun u => gate_bounds F u s, fun u => gate_one F u hs, ?_⟩⟩
  intro u hit
  have hs' : s^2 ≤ δ := by
    rw [sq]
    exact (mul_le_of_le_one_right hs.le (le.trans h1)).trans le
  exact near u ((gate_support F u hs hit).trans_le hs')

theorem Close.vertex_error {Q : Finset E} {ε : ℝ} (h : Close b F Q ε u)
    (j : Fin 5) (hj : F j ∈ Q) : dist (u j) (T b u (F j)) < 2*ε := by
  obtain ⟨g, hu, hv⟩ := h.placement
  rw [two_mul]
  exact (dist_triangle_right _ _ (u 0 + g (F j))).trans_lt (add_lt_add (hu j) (hv _ hj))

theorem Close.distinct {Q : Finset E} {ε : ℝ} (h : Close b F Q ε u)
    (sep : ∀ i j, i ≠ j → 2*ε ≤ dist (F i) (F j)) : Function.Injective u := by
  obtain ⟨g, hu, _⟩ := h.placement
  intro i j hij
  by_contra hne
  have he := dist_triangle_left (u 0 + g (F i)) (u 0 + g (F j)) (u i)
  rw [dist_add_left, g.isometry.dist_eq, hij] at he
  have hi := hu i
  rw [hij] at hi
  linarith [hu j, sep i j hne]

/-! ## Passing from the moving frame to the geometric penalty -/

variable {P : Type*} {Q : Finset E} {ε R outer : ℝ}

def scene (b : Module.Basis (Fin 3) ℝ E) (F : Frame E) (Q : Finset E)
    (ε R outer : ℝ) (u : Frame E) (point : P → E) : FlatWindows.Scene E P Q Entry where
  point := point
  prediction z := T b u z.val
  root := u 0
  ε := ε
  R := R
  outer := outer
  residual := residual F u

theorem Close.spaced (h : Close b F Q ε u) (he : 0 < ε) (hr : 0 ≤ R) (hc : R < outer)
    (inset : ∀ v ∈ Q, ‖v‖ + 3*ε ≤ R)
    (sep : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → 6*ε ≤ dist v w)
    {point : P → E} (apart : ∀ i j, i ≠ j → 4*ε ≤ dist (point i) (point j)) :
    (scene b F Q ε R outer u point).Spaced := by
  obtain ⟨g, _, near⟩ := h.placement
  refine ⟨he, hr, hc, ?_, ?_, apart⟩
  · intro z
    change dist (T b u z.val) (u 0) + 2*ε ≤ R
    have hb := dist_triangle (T b u z.val) (u 0 + g z.val) (u 0)
    have hv : dist (u 0 + g z.val) (u 0) = ‖z.val‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, g.norm_map]
    rw [hv] at hb
    linarith [near _ z.property, inset _ z.property]
  · intro v w ne
    change 4*ε ≤ dist (T b u v.val) (T b u w.val)
    have hv := dist_triangle_left (u 0 + g v.val) (u 0 + g w.val) (T b u v.val)
    rw [dist_add_left, g.isometry.dist_eq] at hv
    have hw := dist_triangle (T b u v.val) (T b u w.val) (u 0 + g w.val)
    linarith [near _ v.property, near _ w.property,
      sep _ v.property _ w.property (fun e => ne (Subtype.ext e))]

variable [Fintype P]

theorem penalty_smooth (b : Module.Basis (Fin 3) ℝ E) (F : Frame E) (Q : Finset E)
    (ε R outer : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {frames : V → Frame E} {points : V → P → E}
    (hf : ContDiff ℝ ∞ frames) (hp : ∀ p, ContDiff ℝ ∞ (fun v => points v p)) :
    ContDiff ℝ ∞ (fun v => (scene b F Q ε R outer (frames v) (points v)).penalty) := by
  refine FlatWindows.Scene.penalty_smooth _ ε R outer (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_
  · intro ij
    exact (residual_smooth F ij).comp hf
  · intro p
    simp only [scene, dist_eq_norm]
    exact ((hp p).sub ((contDiff_apply ℝ _ 0).comp hf)).norm_sq ℝ
  · intro p z
    simp only [scene, dist_eq_norm]
    exact ((hp p).sub ((T_smooth b z.val).comp hf)).norm_sq ℝ

/-- Zero geometric cost identifies the entire checked patch with the
occupied reference labels, in one common rigid placement. -/
theorem exact_scene (base : Based b F) {point : P → E}
    (ok : (scene b F Q ε R outer u point).Spaced)
    (zero : (scene b F Q ε R outer u point).penalty = 0) :
    ∃ g : E ≃ₗᵢ[ℝ] E, (∀ i, u i = u 0 + g (F i)) ∧
      (∀ v, T b u v = u 0 + g v) ∧
      ∀ x, dist x (u 0) ≤ R → ((∃ p, point p = x) ↔
        ∃ z : Q, u 0 + g z.val = x ∧ (scene b F Q ε R outer u point).occupancy z = 1) := by
  have hz : defect F u = 0 := by
    apply Finset.sum_eq_zero
    intro ij _
    have he : residual F u ij = 0 := FlatWindows.Scene.residual_zero ok zero ij
    rw [he, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨g, vert, pred⟩ := exact_placement base hz
  refine ⟨g, vert, pred, ?_⟩
  intro x hx
  simpa only [scene, pred] using FlatWindows.Scene.exact_patch ok zero x hx

omit [Fintype P] in
/-- The tolerance is independent of the number of nearby particles and
of the window radii. Only nonnegativity of the other two penalties is used. -/
theorem small_scene (base : Based b F) (Q : Finset E) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (P : Type) [Fintype P] (point : P → E) (u : Frame E)
      (ε R outer : ℝ), (scene b F Q ε R outer u point).Spaced →
      (scene b F Q ε R outer u point).penalty < η → Close b F Q δ u := by
  obtain ⟨s, hs, _, near⟩ := uniform_close base Q hd
  refine ⟨s^2, sq_pos_of_pos hs, ?_⟩
  intro P inst point u ε R outer ok small
  have hh : defect F u ^ 2 < s^2 := (FlatWindows.Scene.parts_le ok).1.trans_lt small
  apply near
  by_contra! hge
  exact hh.not_ge (pow_le_pow_left₀ hs.le hge 2)

/-! ## Uniform exactness on the true periodic pattern -/

section Periodic
open Geometry FrameMatrix

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Module.Basis (Fin 3) ℝ V) {B : Type} [Fintype B] (a : B → Space)

theorem physical_differences (R : ℝ) :
    {v : V | (∃ x ∈ physical L a, x + v ∈ physical L a) ∧ ‖v‖ ≤ R}.Finite := by
  have cover (x : Space) (hx : x ∈ CommonRead.points a) :
      ∃ t ∈ Set.range a, ∃ r : Lattice, x = t + embed r := by
    obtain ⟨i, r, he⟩ := hx
    exact ⟨a i, Set.mem_range_self _, r, he⟩
  let f := L.equivFunL.toContinuousLinearMap
  have finite := FifthPoint.bounded_differences (Set.finite_range a) cover (‖f‖ * R)
  apply (finite.image L.equivFun.symm).subset
  rintro v ⟨⟨x, hx, hxv⟩, hv⟩
  refine ⟨L.equivFun v, ⟨⟨L.equivFun x, hx, ?_⟩, ?_⟩, LinearEquiv.symm_apply_apply _ _⟩
  · rw [← map_add]
    exact hxv
  · intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (f v) i).trans (f.le_opNorm_of_le hv)

theorem periodic_gap (F : Frame V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Frame V, (∀ i, u i ∈ physical L a) →
      defect F u < δ → defect F u = 0 := by
  let D (i : Fin 5) := {v : V | (∃ x ∈ physical L a, x + v ∈ physical L a) ∧
    ‖v‖ ≤ ‖F i - F 0‖ + 1}
  let K := {v : Frame V | ∀ i, v i ∈ D i}
  have finite : K.Finite := Set.Finite.pi' (t := D) fun i => physical_differences L a _
  let bad := {v ∈ K | defect F v ≠ 0}
  have fin : bad.Finite := finite.subset fun _ h => h.1
  obtain ⟨m, hm, low⟩ : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ bad, m ≤ defect F v := by
    rcases bad.eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨v,hv,hmin⟩ := Set.exists_min_image bad (defect F) fin hn
    exact ⟨_, lt_of_le_of_ne (defect_nonneg _ _) (Ne.symm hv.2), hmin⟩
  refine ⟨min 1 m, lt_min one_pos hm, ?_⟩
  intro u hu small
  have mem : center u ∈ K := by
    intro i
    refine ⟨⟨u 0, hu 0, ?_⟩, center_bound (small.trans_le (min_le_left ..)) i⟩
    rw [center, add_sub_cancel]
    exact hu i
  by_contra ne
  have h := low _ ⟨mem, by rwa [defect_center]⟩
  rw [defect_center] at h
  exact (small.trans_le (min_le_right ..)).not_ge h

/-- One width works for all competitors and all exact target views.
It can be decreased later without losing either conclusion. -/
theorem periodic_gate {b : Module.Basis (Fin 3) ℝ V} {F : Frame V} (base : Based b F)
    (Q : Finset V) {ε : ℝ} (hp : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      ∀ u : Frame V, gate F s u ≠ 0 → Close b F Q ε u ∧
        ((∀ i, u i ∈ physical L a) → defect F u = 0 ∧ gate F s u = 1) := by
  obtain ⟨r, hr, h1, near⟩ := choose_gate base Q hp
  obtain ⟨δ, hd, strong⟩ := periodic_gap L a F
  refine ⟨min r δ, lt_min hr hd, (min_le_left ..).trans h1, ?_⟩
  intro s hs hsr u gateNZ
  have le := hsr.trans (min_le_left ..)
  refine ⟨(near s hs le).2.2.2 u gateNZ, fun inside => ?_⟩
  have hsq : s^2 ≤ δ := by
    rw [sq]
    exact (mul_le_of_le_one_right hs.le (le.trans h1)).trans (hsr.trans (min_le_right ..))
  have zero := strong u inside ((gate_support F u hs gateNZ).trans_le hsq)
  exact ⟨zero, gate_one F u hs (zero.trans_le (sq_nonneg _))⟩

/-- Order the five abstract frame points in the same physical coordinates
as the periodic target, with the extra point last. -/
def template (v : Fin 3 → Space) (t : ℤ) : Frame V :=
  fun i => L.equivFun.symm (![0, v 0, v 1, v 2, embed (FifthPoint.curve t)] i)

theorem template_based {v : Fin 3 → Space} (hv : LinearIndependent ℝ v) (t : ℤ) :
    ∃ b : Module.Basis (Fin 3) ℝ V, Based b (template L v t) := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (Module.finrank_fintype_fun_eq_card ℝ).symm
  refine ⟨b.map L.equivFun.symm, ?_, ?_⟩
  · exact map_zero L.equivFun.symm
  · intro i
    rw [Module.Basis.map_apply]
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i <;> rfl

theorem template_range (v : Fin 3 → Space) (t : ℤ) (x : Space) :
    x ∈ FrameMatrix.five v t ↔ ∃ i, L.equivFun (template L v t i) = x := by
  simp only [template, LinearEquiv.apply_symm_apply]
  constructor
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨4, rfl⟩
    · exact ⟨0, rfl⟩
    · refine ⟨axis i, ?_⟩
      fin_cases i <;> rfl
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 3)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin 3)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin 3)))
    · exact Set.mem_insert _ _

omit [Fintype B] in
theorem exact_direction {b : Module.Basis (Fin 3) ℝ V} {v : Fin 3 → Space} {t : ℤ}
    {u : Frame V} (base : Based b (template L v t))
    (inside : ∀ i, u i ∈ physical L a) (zero : defect (template L v t) u = 0) :
    ∃ g ∈ directions L a (FrameMatrix.five v t),
      (∀ i, u i = u 0 + g (template L v t i)) ∧
      ∀ z, T b u z = u 0 + g z := by
  obtain ⟨g, verts, pred⟩ := exact_placement base zero
  refine ⟨g, ⟨L.equivFun (u 0), ?_⟩, verts, pred⟩
  intro x hx
  obtain ⟨i, rfl⟩ := (template_range L v t x).mp hx
  rw [matrix_apply, LinearEquiv.symm_apply_apply, ← map_add, ← verts]
  exact inside i

/-- The same smooth gate that controls arbitrary approximate frames
accepts only the finitely enumerated directions on the periodic target. -/
theorem template_gate {v : Fin 3 → Space} (hv : LinearIndependent ℝ v) (t : ℤ)
    (Q : Finset V) {ε : ℝ} (hp : 0 < ε) :
    ∃ (b : Module.Basis (Fin 3) ℝ V) (r : ℝ), Based b (template L v t) ∧ 0 < r ∧
      (directions L a (FrameMatrix.five v t)).Finite ∧
      ∀ s : ℝ, 0 < s → s ≤ r → ∀ u : Frame V, gate (template L v t) s u ≠ 0 →
        Close b (template L v t) Q ε u ∧
        ((∀ i, u i ∈ physical L a) → gate (template L v t) s u = 1 ∧
          ∃ g ∈ directions L a (FrameMatrix.five v t),
            (∀ i, u i = u 0 + g (template L v t i)) ∧
            ∀ z, T b u z = u 0 + g z) := by
  obtain ⟨b, base⟩ := template_based L hv t
  obtain ⟨r, hr, _, valid⟩ := periodic_gate L a base Q hp
  refine ⟨b, r, base, hr, directions_finite L a hv (Set.subset_insert ..), ?_⟩
  intro s hs le u hit
  obtain ⟨close, exact_target⟩ := valid s hs le u hit
  refine ⟨close, fun inside => ?_⟩
  obtain ⟨zero, one⟩ := exact_target inside
  exact ⟨one, exact_direction L a base inside zero⟩

/-- Use the quotient computation's original coordinate labels as indices,
while all distances and smooth predictions remain in physical space. -/
def indexedScene (b : Module.Basis (Fin 3) ℝ V) (F : Frame V) (Q : Finset Space)
    (ε R outer : ℝ) (u : Frame V) (point : P → V) : FlatWindows.Scene V P Q Entry where
  point := point
  prediction z := T b u (L.equivFun.symm z.val)
  root := u 0
  ε := ε
  R := R
  outer := outer
  residual := residual F u

omit [Fintype B] [Fintype P] in
theorem indexed_spaced {b : Module.Basis (Fin 3) ℝ V} {F u : Frame V} {Q : Finset Space}
    (h : Close b F (Q.image L.equivFun.symm) ε u)
    (he : 0 < ε) (hr : 0 ≤ R) (hc : R < outer)
    (inset : ∀ v ∈ Q, ‖L.equivFun.symm v‖ + 3*ε ≤ R)
    (sep : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w →
      6*ε ≤ dist (L.equivFun.symm v) (L.equivFun.symm w))
    {point : P → V} (apart : ∀ i j, i ≠ j → 4*ε ≤ dist (point i) (point j)) :
    (indexedScene L b F Q ε R outer u point).Spaced := by
  have ok : (scene b F (Q.image L.equivFun.symm) ε R outer u point).Spaced := by
    refine h.spaced he hr hc ?_ ?_ apart
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      exact inset z hz
    · intro v hv w hw ne
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact sep z hz y hy (fun eq => ne (congrArg _ eq))
  let label (z : Q) : Q.image L.equivFun.symm :=
    ⟨_, Finset.mem_image_of_mem _ z.property⟩
  refine ⟨he, hr, hc, fun z => ok.inset (label z), ?_, apart⟩
  intro v w ne
  exact ok.labels (label v) (label w)
    (fun eq => ne (Subtype.ext (L.equivFun.symm.injective (congrArg Subtype.val eq))))

end Periodic

end
end PairLab.FrameWindow
