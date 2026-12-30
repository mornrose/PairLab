module

public import PairLab.KernelLaw
public import PairLab.PhysicalSpace

@[expose] public section

/-! Transfer the two lower-bound crystals from their orthogonal
coordinates to the ordinary three-dimensional Euclidean space. -/
namespace PairLab.EuclideanPair
open Geometry
open scoped Classical
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem gram_pos (i : Fin 3) : 0 < crystalGram i := by
  unfold crystalGram
  split_ifs <;> positivity

theorem scale_ne (i : Fin 3) : Real.sqrt (crystalGram i) ≠ 0 :=
  (Real.sqrt_pos.mpr (gram_pos i)).ne'

def pos : Space ≃ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 (fun i => Real.sqrt (crystalGram i) * x i)
  invFun y i := (Real.sqrt (crystalGram i))⁻¹ * y i
  map_add' x y := by
    ext i
    exact mul_add _ _ _
  map_smul' t x := by
    ext i
    exact mul_left_comm _ _ _
  left_inv x := by
    funext i
    exact inv_mul_cancel_left₀ (scale_ne i) _
  right_inv y := by
    ext i
    exact mul_inv_cancel_left₀ (scale_ne i) _

theorem pos_apply (x : Space) (i : Fin 3) : pos x i = Real.sqrt (crystalGram i) * x i := rfl

theorem pos_norm (x : Space) : ‖pos x‖ ^ 2 = sqLength crystalGram x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [pos_apply, mul_pow, Real.sq_sqrt (gram_pos _).le, sqLength]

theorem pos_dist (x y : Space) :
    dist (pos x) (pos y) ^ 2 = sqLength crystalGram (x - y) := by
  rw [dist_eq_norm, ← map_sub, pos_norm]

def X (δ : Bool) : Set E := pos '' PhysicalSpace.crystal δ

theorem mem_X (δ : Bool) (x : Space) : pos x ∈ X δ ↔ x ∈ PhysicalSpace.crystal δ :=
  ⟨fun ⟨_, hy, he⟩ => pos.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem nonempty (δ : Bool) : (X δ).Nonempty := (PhysicalSpace.nonempty δ).image pos

theorem different : X true ∉ Ground.copies (X false) := by
  rintro ⟨O, t, h⟩
  let F : Space ≃ Space := pos.toEquiv.trans
    (O.toEquiv.trans ((Equiv.addLeft t).trans pos.symm.toEquiv))
  have Fpos (v : Space) : pos (F v) = t + O (pos v) := pos.apply_symm_apply _
  apply PhysicalSpace.not_congruent_real
  refine ⟨F, ?_, ?_⟩
  · intro x y
    rw [← pos_dist, ← pos_dist, Fpos, Fpos, dist_add_left, O.isometry.dist_eq]
  · intro v
    rw [← mem_X, ← mem_X, Fpos]
    exact (h (pos v)).symm

/-- A full-rank common period lattice suffices, without minimality. -/
theorem repeats (δ : Bool) :
    ∃ L : Module.Basis (Fin 3) ℝ E, ∀ r : Lattice, ∀ y,
      y ∈ X δ ↔ y + L.equivFun.symm (embed r) ∈ X δ := by
  obtain ⟨N, hN, periods⟩ := PhysicalSpace.full_rank_periods
  let B := (LinearEquiv.smulOfNeZero ℝ Space (N : ℝ) (Nat.cast_ne_zero.mpr hN.ne')).trans pos
  refine ⟨Module.Basis.ofEquivFun B.symm, ?_⟩
  intro r y
  obtain ⟨v, rfl⟩ := pos.surjective y
  rw [Module.Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  have he : B (embed r) = pos (embed (N • r)) := by
    change pos ((N : ℝ) • embed r) = _
    apply congrArg pos
    funext j
    simp [embed]
  rw [he, ← map_add, mem_X, mem_X]
  exact periods δ r v

theorem local_fin (δ : Bool) : ∀ z : E, ∀ R : ℝ, {y ∈ X δ | dist y z ≤ R}.Finite := by
  intro z R
  apply ((PhysicalSpace.finite_ball δ ((R + ‖z‖)^2)).image pos).subset
  rintro _ ⟨⟨x, hx, rfl⟩, close⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  have le := dist_triangle (pos x) z (0 : E)
  rw [dist_zero_right, dist_zero_right] at le
  rw [← pos_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (le.trans (add_le_add_left close _)) 2

end
end PairLab.EuclideanPair
