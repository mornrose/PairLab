module
public import PairLab.Classes
public import PairLab.Characters

@[expose] public section
namespace PairLab.Slice
open MvPolynomial Splitting Degree GroupLayers
open scoped Classical
noncomputable section
variable {α β I : Type} [Fintype α]

/-- Combine per-layer selectors with an arbitrary common degree budget. -/
theorem assemble {D t : ℕ} (points : α → I → ℝ) (T : Finset α)
    (label : α → β) (layers : Finset β) (targets : ∀ i ∈ T, label i ∈ layers)
    (build : ∀ b ∈ layers, ∃ p : MvPolynomial I ℝ, 4 * t + p.totalDegree ≤ D ∧
      ∀ i, label i = b → (i ∈ T → eval (points i) p = 0) ∧ (i ∉ T → 1 ≤ eval (points i) p))
    (interpolate : ∀ b ∈ layers, ∃ q : MvPolynomial I ℝ, q.totalDegree ≤ 4 * t ∧
      ∀ i, label i ∈ layers → eval (points i) q = if label i = b then 1 else 0)
    (F : MvPolynomial I ℝ) (hF : F.totalDegree ≤ D)
    (zero : ∀ i, label i ∈ layers → eval (points i) F = 0)
    (outside : ∀ i, label i ∉ layers → 0 < eval (points i) F) :
    ∃ p : MvPolynomial I ℝ, p.totalDegree ≤ D ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  have term (b : β) (hb : b ∈ layers) :
      ∃ q : MvPolynomial I ℝ, q.totalDegree ≤ D ∧ ∀ i, label i ∈ layers →
        (label i ≠ b → eval (points i) q = 0) ∧ (label i = b →
          (i ∈ T → eval (points i) q = 0) ∧ (i ∉ T → 1 ≤ eval (points i) q)) := by
    obtain ⟨p,hp,hvalue⟩ := build b hb
    obtain ⟨q, hq, hval⟩ := interpolate b hb
    refine ⟨q * p, (totalDegree_mul _ _).trans (by omega), ?_⟩
    intro i hi
    rw [map_mul, hval i hi]
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    rw [ite_eq_left h, one_mul]
    exact hvalue i h
  choose! q degree val using term
  let Q := ∑ b ∈ layers, q b
  have hQ : Q.totalDegree ≤ D := totalDegree_finsetSum_le degree
  have inside (i : α) (hi : label i ∈ layers) :
      (i ∈ T → eval (points i) Q = 0) ∧ (i ∉ T → 1 ≤ eval (points i) Q) := by
    unfold Q
    rw [map_sum, Finset.sum_eq_single_of_mem (label i) hi]
    · exact (val (label i) hi i hi).2 rfl
    · exact fun b hb h => (val b hb i hi).1 (Ne.symm h)
  let ratio (i : α) := (1 - eval (points i) Q) / eval (points i) F
  let M := ∑ i, |ratio i|
  have bound (i : α) : ratio i ≤ M :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |ratio j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨Q + C M * F, (totalDegree_add _ _).trans (max_le hQ
    ((totalDegree_mul _ _).trans (by simpa using hF))), ?_, ?_⟩
  · intro i hi
    have hin := targets i hi
    rw [map_add, map_mul, zero i hin, mul_zero, add_zero, (inside i hin).1 hi]
  · intro i hi
    rw [map_add, map_mul, eval_C]
    by_cases hin : label i ∈ layers
    · rw [zero i hin, mul_zero, add_zero]
      exact (inside i hin).2 hi
    · have h := (div_le_iff₀ (outside i hin)).mp (bound i)
      linarith only [h]

end
end PairLab.Slice
