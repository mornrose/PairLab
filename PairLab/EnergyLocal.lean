module

public import PairLab.EnergyLaw
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Locality on particle labels. The gate and its center are fixed for
each ordered frame in the ambient table. An insertion outside its ball
cannot activate a missing vertex or change any reading. -/

namespace PairLab.EnergyLaw.Law
open scoped Classical
noncomputable section

variable {E I J B P : Type} [NormedAddCommGroup E] (D : Law E I J B) {R : ℝ}

private theorem sum_insert_zero (U S : Finset P) (p : P) (w : P → ℝ) (zero : w p = 0) :
    (∑ k ∈ U with k ∈ insert p S, w k) = ∑ k ∈ U with k ∈ S, w k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = p <;> simp [h, zero]

theorem frame_far [Fintype P]
    (frame : ∀ u, D.gate u ≠ 0 → ∀ i, dist (u i) (u 0) ≤ R)
    (outside : ∀ u, D.gate u ≠ 0 → ∀ y, R < dist y (u 0) →
      (∀ i, D.weight u y i = 0) ∧ D.error u y = 0)
    (x : P → E) (a : Fin 5 ↪ P) (p : P) (far : R < dist (x p) (x (a 0))) (S : Finset P) :
    (D.frameData x a).value D.s D.w (insert p S) = (D.frameData x a).value D.s D.w S := by
  let f := D.frameData x a
  change f.value D.s D.w (insert p S) = f.value D.s D.w S
  by_cases gate : D.gate (x ∘ a) = 0
  · have zero (T : Finset P) : f.charge D.s D.w T = 0 := by
      rw [Evaluation.Frame.charge, Certificate.price, Penalty.frame_eval,
        show f.gate = 0 from gate, zero_mul]
    simp only [Evaluation.Frame.value, zero, ite_self]
  have notVertex : p ∉ f.vertices := by
    intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact far.not_ge (frame _ gate i)
  have active : f.vertices ⊆ insert p S ↔ f.vertices ⊆ S := by
    constructor
    · intro h i hi
      exact (Finset.mem_insert.mp (h hi)).resolve_left (fun e => notVertex (e ▸ hi))
    · exact fun h i hi => Finset.mem_insert_of_mem (h hi)
  obtain ⟨weight, error⟩ := outside _ gate _ far
  have read : f.readings (insert p S) = f.readings S := by
    funext i
    exact sum_insert_zero f.vicinity S p (f.window i) (weight i)
  have geometry : f.geometry (insert p S) = f.geometry S :=
    congrArg (f.fixed + ·) (sum_insert_zero f.region S p f.error error)
  simp only [Evaluation.Frame.value, active, Evaluation.Frame.charge, geometry, read]

theorem crowd_far [Fintype P] (hR : 0 ≤ R)
    (near : ∀ y z, R < dist z y → D.near y z = 0)
    (x : P → E) (k p : P) (far : R < dist (x p) (x k)) (S : Finset P) :
    Degree.crowd k Finset.univ (fun j => D.near (x k) (x j)) (insert p S) =
      Degree.crowd k Finset.univ (fun j => D.near (x k) (x j)) S := by
  have ne : k ≠ p := by rintro rfl; rw [dist_self] at far; exact far.not_ge hR
  have eq := sum_insert_zero (Finset.univ.erase k) S p (fun j => D.near (x k) (x j))
    (near _ _ far)
  rw [Degree.crowd, Degree.crowd, eq]
  simp only [Finset.mem_insert, ne, false_or]

/-- A sum of terms, each supported in its own ball, has zero mixed
difference whenever the pair cannot fit together in any such ball. -/
private theorem mixed_sum {K : Type} [Fintype K] (x : P → E) (i j : P)
    (far : 2*R < dist (x i) (x j)) (root : K → E) (term : K → Finset P → ℝ)
    (blind : ∀ k p, R < dist (x p) (root k) → ∀ S,
      term k (insert p S) = term k S) (T : Finset P) :
    ((∑ k, term k (insert i (insert j T))) - (∑ k, term k (insert j T))) -
      ((∑ k, term k (insert i T)) - (∑ k, term k T)) = 0 := by
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : R < dist (x i) (root k)
  · rw [blind k i hi, blind k i hi, sub_self, sub_self, sub_zero]
  · have hj : R < dist (x j) (root k) := by
      have h := dist_triangle (x i) (root k) (x j)
      rw [dist_comm (root k)] at h
      linarith
    rw [Finset.insert_comm, blind k j hj, blind k j hj, sub_self]

theorem locality (hR : 0 ≤ R)
    (frame : ∀ u, D.gate u ≠ 0 → ∀ i, dist (u i) (u 0) ≤ R)
    (outside : ∀ u, D.gate u ≠ 0 → ∀ y, R < dist y (u 0) →
      (∀ i, D.weight u y i = 0) ∧ D.error u y = 0)
    (near : ∀ y z, R < dist z y → D.near y z = 0) :
    D.family.Local (2*R) := by
  intro P _ x i j _ far T _ _
  have frames := mixed_sum x i j far (fun a : Fin 5 ↪ P => x (a 0))
    (fun a => (D.frameData x a).value D.s D.w) (D.frame_far frame outside x) T
  have crowd := mixed_sum x i j far x
    (fun k => Degree.crowd k Finset.univ (fun j => D.near (x k) (x j))) (D.crowd_far hR near x) T
  simp only [D.formula]
  linear_combination frames + D.pressure * crowd

end
end PairLab.EnergyLaw.Law
