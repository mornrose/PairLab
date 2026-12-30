module

public import PairLab.Candidate
public import PairLab.TargetCell

@[expose] public section

/-! Recenter a frame at the cell representative of its first vertex.
The enumeration of the outer ball changes, but all physical observations
are unchanged, even for inexact frames. -/

namespace PairLab.Recenter
open Geometry FrameWindow Template PhysicalLaw Packing Candidate
open scoped Classical
noncomputable section

variable {E B I Λ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [AddCommGroup Λ] {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
  {b : Fin 3 → Space} {t : ℤ} (p : Plan L a b t) (C : Cell I Λ E)

omit [InnerProductSpace ℝ E] [Fintype I] in
theorem mem_shift (z : Λ) (y : E) :
    y + C.shift z ∈ cloud C ↔ y ∈ cloud C := by
  constructor
  · rintro ⟨⟨i, w⟩, hw⟩
    refine ⟨(i, w - z), ?_⟩
    change C.site i + C.shift w = y + C.shift z at hw
    simp only [Cell.y, map_sub, ← add_sub_assoc, hw, add_sub_cancel_right]
  · rintro ⟨⟨i,w⟩,rfl⟩
    exact ⟨(i, w + z), by simp only [Cell.y, map_add, add_assoc]⟩

omit [InnerProductSpace ℝ E] in
theorem pool_shift (z : Λ) (x : E) (R : ℝ) :
    Detection.pool (finite C) (x + C.shift z) R =
      (Detection.pool (finite C) x R).image (fun y => y + C.shift z) := by
  ext y
  rw [Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y - C.shift z, ?_, sub_add_cancel ..⟩
    rw [Detection.mem_pool] at hy ⊢
    rw [← mem_shift C z (y - C.shift z), sub_add_cancel,
      ← dist_add_right (y - C.shift z) x (C.shift z), sub_add_cancel]
    exact hy
  · rintro ⟨w, hw, rfl⟩
    rwa [Detection.mem_pool, mem_shift, dist_add_right, ← Detection.mem_pool]

omit [InnerProductSpace ℝ E] in
theorem sum_shift (z : Λ) (x : E) (R : ℝ) (f g : E → ℝ)
    (cov : ∀ y, f (y + C.shift z) = g y) :
    (∑ y : Detection.pool (finite C) (x + C.shift z) R, f y.val) =
      ∑ y : Detection.pool (finite C) x R, g y.val := by
  rw [Finset.sum_coe_sort _ f, Finset.sum_coe_sort _ g, pool_shift,
    Finset.sum_image (show Function.Injective (fun y : E => y + C.shift z)
      from fun _ _ eq => add_right_cancel eq).injOn]
  exact Finset.sum_congr rfl fun y _ => cov y

omit [InnerProductSpace ℝ E] in
theorem gate_shift (F v : Frame E) (r : ℝ) (x : E) :
    gate F r (fun i => v i + x) = gate F r v := by
  simp only [gate, defect, FrameWindow.residual, add_sub_add_right_eq_sub]

theorem predict_shift (v : Frame E) (x d : E) :
    T p.basis (fun i => v i + x) d = T p.basis v d + x := by
  simp only [T_apply, add_sub_add_right_eq_sub]
  exact add_right_comm ..

private theorem scene_penalty (v : Frame E) :
    (Detection.scene p (finite C) v).penalty =
      defect (template L b t) v ^ 2 +
      ∑ y : Detection.pool (finite C) (v 0) p.outer, p.params.error v y.val := by
  unfold Params.error
  rw [Finset.sum_add_distrib, ← add_assoc]
  rfl

/-- Reindexing all particles in the observation ball by one period
preserves the entire readout and the frame and particle penalties. -/
theorem transport (z : Λ) (v : Frame E) :
    Detection.read p (finite C) (fun i => v i + C.shift z) = Detection.read p (finite C) v ∧
    (Detection.scene p (finite C) (fun i => v i + C.shift z)).penalty =
      (Detection.scene p (finite C) v).penalty := by
  let v' := fun i => v i + C.shift z
  have pred (d : E) : T p.params.basis v' d = T p.params.basis v d + C.shift z :=
    predict_shift p v (C.shift z) d
  have probe (y : E) (d : Space) :
      p.params.probe v' (y + C.shift z) d = p.params.probe v y d := by
    rw [Params.probe, Params.probe, pred, dist_add_right]
  constructor
  · unfold Detection.read Detection.scene
    rw [← p.readings, ← p.readings]
    funext i
    refine sum_shift C z (v 0) p.outer (fun y => p.params.weight v' y i)
      (fun y => p.params.weight v y i) ?_
    intro y
    simp only [Params.weight, probe]
  · rw [scene_penalty, scene_penalty]
    refine congrArg₂ (· + ·) ?_ (sum_shift C z (v 0) p.outer
      (p.params.error v') (p.params.error v) ?_)
    · simp only [defect, FrameWindow.residual, add_sub_add_right_eq_sub]
    · intro y
      simp only [Params.error, Params.miss, probe, pred, dist_add_right]
      rw [show v' 0 = v 0 + C.shift z by rfl, dist_add_right]

theorem active_iff (z : Λ) (v : Frame E) (r : ℝ) (A : Degree.Poly Space) :
    Detection.Active p (finite C) r A (fun i => v i + C.shift z) ↔
      Detection.Active p (finite C) r A v := by
  simp only [Detection.Active, mem_shift, Plan.active, gate_shift, (transport p C z v).1]

theorem accurate_iff [Fintype B] (G : Type) [Group G] [DistribMulAction G Space]
    (z : Λ) (v : Frame E) :
    Detection.Accurate p (finite C) G (fun i => v i + C.shift z) ↔
      Detection.Accurate p (finite C) G v := by
  rw [Detection.Accurate, Detection.Accurate, (transport p C z v).1, (transport p C z v).2]

theorem listed_active (f : running p C) (A : Degree.Poly Space) :
    Detection.Active p (finite C) p.params.cutoffRad A (u C f.val) ↔
      MvPolynomial.eval (Detection.read p (finite C) (u C f.val)) A ≠ 0 := by
  exact ⟨fun h => h.2.2, fun h =>
    ⟨fun j => ⟨f.val.2 j, rfl⟩, ((running_iff p C _).mp f.property).2, h⟩⟩

/-- No two cell-rooted listed frames differ by a nonzero period. -/
theorem shift_unique {f g : running p C} {z : Λ}
    (eq : u C f.val = fun j => u C g.val j + C.shift z) : z = 0 ∧ f = g := by
  have head : C.y (f.val.1, 0) = C.y (g.val.1, z) := by
    have h := congrFun eq 0
    simp only [u, Function.comp_apply, ((running_iff p C _).mp f.property).1,
      ((running_iff p C _).mp g.property).1, Cell.y, map_zero, add_zero] at h
    simpa only [Cell.y, map_zero, add_zero] using h
  have hz : z = 0 := (congrArg Prod.snd (C.distinct head)).symm
  have h₁ : f.val.1 = g.val.1 := congrArg Prod.fst (C.distinct head)
  have h₂ : f.val.2 = g.val.2 := by
    apply Function.Embedding.ext
    intro j
    apply C.distinct
    simpa only [hz, map_zero, add_zero, u, Function.comp_apply, Cell.y] using congrFun eq j
  exact ⟨hz, Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))⟩

section Setup
variable {i : B} (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)

/-- The template occurs in the target. Its built-in separation margin
is already more than twice the error in each placed vertex. -/
theorem distinct {r : ℝ} {v : Frame E} (active : p.active r v) :
    Function.Injective v := by
  apply (p.close active).distinct
  obtain ⟨j, _⟩ := s.identity
  intro k m ne
  have diff : placed s j k ≠ placed s j m := by
    intro h
    exact ne (TargetCell.template_injective s (j.val.1.injective (add_left_cancel h)))
  have gap := p.separation _ (placed_inside s j k) _ (placed_inside s j m) diff
  simp only [placed, place, dist_add_left, j.val.1.isometry.dist_eq] at gap
  linarith only [gap, p.positive]

/-- Every active physical frame has a cell-rooted representative, without
any assumption on the separation of the competing periodic configuration. -/
theorem representative {v : Frame E} (inside : ∀ j, v j ∈ cloud C)
    (active : p.active p.params.cutoffRad v) :
    ∃ (f : running p C) (z : Λ), u C f.val = fun j => v j + C.shift z := by
  choose l hl using (show ∀ j, ∃ y, C.y y = v j from inside)
  let z := -(l 0).2
  let w := fun j => ((l j).1, (l j).2 + z)
  have hw (j) : C.y (w j) = v j + C.shift z := by
    rw [← hl j]
    simp only [Cell.y, w, map_add, add_assoc]
  have inj : Function.Injective w := by
    intro j k h
    apply distinct s p active
    exact add_right_cancel ((hw j).symm.trans ((congrArg C.y h).trans (hw k)))
  let F : Listed I Λ := ⟨(l 0).1, ⟨w,inj⟩⟩
  have eq : u C F = fun j => v j + C.shift z := funext hw
  have hf : F ∈ running p C := by
    apply (running_iff p C _).mpr
    refine ⟨show w 0 = ((l 0).1, 0) by simp only [w, z, add_neg_cancel], ?_⟩
    rw [eq, Plan.active, gate_shift]
    exact active
  exact ⟨⟨F,hf⟩,z,eq⟩

variable [Fintype B] {G : Type} [Group G] [DistribMulAction G Space]
  (A : Degree.Poly Space)

theorem all_accurate
    (checked : ∀ f : running p C,
      Detection.Active p (finite C) p.params.cutoffRad A (u C f.val) →
      Detection.Accurate p (finite C) G (u C f.val)) :
    ∀ v, Detection.Active p (finite C) p.params.cutoffRad A v →
      Detection.Accurate p (finite C) G v := by
  intro v hv
  obtain ⟨f, z, eq⟩ := representative C s p hv.1 hv.2.1
  have ok := checked f (by rw [eq]; exact (active_iff p C z v _ A).mpr hv)
  rw [eq] at ok
  exact (accurate_iff p C G z v).mp ok

theorem of_eval
    (checked : ∀ f : running p C,
      MvPolynomial.eval (Detection.read p (finite C) (u C f.val)) A ≠ 0 →
      Detection.Accurate p (finite C) G (u C f.val)) :
    ∀ v, Detection.Active p (finite C) p.params.cutoffRad A v →
      Detection.Accurate p (finite C) G v :=
  all_accurate C s p A (fun f h => checked f h.2.2)

omit [Fintype B] in
theorem active_exists :
    (∃ v, Detection.Active p (finite C) p.params.cutoffRad A v) ↔
      ∃ f : running p C, MvPolynomial.eval (Detection.read p (finite C) (u C f.val)) A ≠ 0 := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨f, z, eq⟩ := representative C s p hv.1 hv.2.1
    exact ⟨f, by rw [eq, (transport p C z v).1]; exact hv.2.2⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, (listed_active p C f A).mpr hf⟩

theorem congruent
    (full : PairStabilizer.Full (RealData.b a))
    (apart : Detection.Apart (cloud C) p.ε)
    (room : Detection.Room p A) (used : WindowInputs.used A ⊆ p.Q) :
    letI := s.coordinateAction
    (∀ f : running p C,
      MvPolynomial.eval (Detection.read p (finite C) (u C f.val)) A ≠ 0 →
      Detection.Accurate p (finite C) s.group (u C f.val)) →
    (∃ f : running p C, MvPolynomial.eval (Detection.read p (finite C) (u C f.val)) A ≠ 0) →
    ∃ (O : E ≃ₗᵢ[ℝ] E) (x : E), ∀ y : E,
      x + O y ∈ cloud C ↔ y ∈ FrameMatrix.physical L a := by
  let := s.coordinateAction
  intro checked start
  exact Detection.congruent (finite C) A s p full apart room used
    (of_eval C s p A checked) ((active_exists C s p A).mpr start)

end Setup
end
end PairLab.Recenter

