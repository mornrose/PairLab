module

public import PairLab.TargetCell
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
Recover the finite motif of a locally finite periodic set from a basis of
its full translation lattice. The half-open cell works for oblique bases
and includes each boundary point in exactly one translate.
-/
namespace PairLab.ReduceCell
open Geometry
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (L : Module.Basis (Fin 3) ℝ E)

def cell : Set Space :=
  {v | L.equivFun.symm v ∈ X ∧ ∀ i, v i ∈ Set.Ico (0 : ℝ) 1}

def floors (v : Space) : Lattice := fun i => ⌊v i⌋

theorem cell_finite (fin : ∀ z : E, ∀ R : ℝ, {y ∈ X | dist y z ≤ R}.Finite) :
    (cell X L).Finite := by
  let f := L.equivFunL.symm.toContinuousLinearMap
  apply ((fin 0 ‖f‖).image L.equivFun).subset
  rintro v ⟨hx, hc⟩
  refine ⟨L.equivFun.symm v, ⟨hx, ?_⟩, L.equivFun.apply_symm_apply _⟩
  rw [dist_zero_right]
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hc i).1]
    exact (hc i).2.le
  exact (f.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

theorem cell_separated : TargetCell.Separated (fun x : cell X L => x.val) := by
  intro x y r eq
  apply Subtype.ext
  funext i
  have h : x.val i - y.val i = (r i : ℝ) := congrFun eq i
  have he : x.val i = y.val i + (r i : ℝ) := sub_eq_iff_eq_add'.mp h
  have h₀ := Int.floor_eq_zero_iff.mpr (x.property.2 i)
  rw [he, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr (y.property.2 i), zero_add] at h₀
  rw [he, h₀, Int.cast_zero, add_zero]

def FullPeriods : Prop :=
  ∀ x : E, (∀ y, y ∈ X ↔ y + x ∈ X) ↔
    ∃ u : Lattice, L.equivFun.symm (embed u) = x

theorem periods (full : FullPeriods X L) (v : Space) :
    (∀ y : Space, L.equivFun.symm y ∈ X ↔ L.equivFun.symm (y + v) ∈ X) ↔
    ∃ u : Lattice, embed u = v := by
  constructor
  · intro h
    have p : ∀ y : E, y ∈ X ↔ y + L.equivFun.symm v ∈ X := by
      intro y
      simpa only [map_add, LinearEquiv.symm_apply_apply] using h (L.equivFun y)
    obtain ⟨u, hu⟩ := (full _).mp p
    exact ⟨u, L.equivFun.symm.injective hu⟩
  · rintro ⟨u, rfl⟩ y
    rw [map_add]
    exact (full _).mpr ⟨u, rfl⟩ _

theorem shift_to_cell (full : FullPeriods X L) {v : Space} (hv : L.equivFun.symm v ∈ X) :
    v - embed (floors v) ∈ cell X L := by
  have per := (periods X L full (embed (floors v))).mpr ⟨_, rfl⟩ (v - embed (floors v))
  rw [sub_add_cancel] at per
  exact ⟨per.mpr hv, fun i => ⟨Int.fract_nonneg (v i), Int.fract_lt_one (v i)⟩⟩

theorem point_iff (full : FullPeriods X L) (v : Space) :
    v ∈ CommonRead.points (fun x : cell X L => x.val) ↔ L.equivFun.symm v ∈ X := by
  constructor
  · rintro ⟨x, u, rfl⟩
    exact ((periods X L full (embed u)).mpr ⟨u, rfl⟩ x.val).mp x.property.1
  · intro hv
    exact ⟨⟨_, shift_to_cell X L full hv⟩, floors v, (sub_add_cancel ..).symm⟩

theorem reduce (hne : X.Nonempty)
    (fin : ∀ z : E, ∀ R : ℝ, {y ∈ X | dist y z ≤ R}.Finite)
    (full : ∀ x : E, (∀ y, y ∈ X ↔ y + x ∈ X) ↔
      ∃ u : Lattice, L.equivFun.symm (embed u) = x) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (a : B → Space),
      TargetCell.Separated a ∧ PairStabilizer.Full (RealData.b a) ∧
      FrameMatrix.physical L a = X := by
  let B := cell X L
  let finB : Fintype B := (cell_finite X L fin).fintype
  obtain ⟨y, hy⟩ := hne
  have rep := shift_to_cell X L full (v := L.equivFun y)
    (by rw [LinearEquiv.symm_apply_apply]; exact hy)
  refine ⟨B, finB, ⟨⟨_, rep⟩⟩, (fun x : B => x.val), cell_separated X L, ?_, ?_⟩
  · apply (RealData.full_periods _).mpr
    intro v
    refine Iff.trans ?_ (periods X L full v)
    exact forall_congr' fun z =>
      iff_congr (point_iff X L full z) (point_iff X L full (z+v))
  · ext z
    exact (point_iff X L full (L.equivFun z)).trans
      (by rw [LinearEquiv.symm_apply_apply])

end
end PairLab.ReduceCell
