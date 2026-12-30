module

public import PairLab.Geometry
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Finite-range kernels restricted to ordered clusters of the parent lattice.
The range parameter is a bound on squared distances from the anchor. -/

namespace PairLab.Physical
open Geometry
noncomputable section

theorem finite_lattice_ball (R : ℝ) :
    {r : Lattice | sqLength crystalGram (embed r) ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_int_gt (Real.sqrt R)
  have box : {r : Lattice | ∀ i, r i ∈ Set.Icc (-N) N}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin 3 => Set.Icc (-N) N) (fun _ => Set.finite_Icc _ _)
  apply box.subset
  intro r hr i
  have h₂ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h₃ : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have bound : (r i : ℝ) ^ 2 ≤ R := by
    change sqLength crystalGram (embed r) ≤ R at hr
    simp [sqLength, crystalGram, embed] at hr
    have h₁ := le_mul_of_one_le_left (sq_nonneg (r 1 : ℝ)) h₂
    have h₂' := le_mul_of_one_le_left (sq_nonneg (r 2 : ℝ)) h₃
    fin_cases i <;> linarith! only [hr, h₁, h₂', sq_nonneg (r 0 : ℝ),
      sq_nonneg (r 1 : ℝ), sq_nonneg (r 2 : ℝ)]
  have ha : |(r i : ℝ)| ≤ N := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt bound).trans hN.le
  exact_mod_cast abs_le.mp ha

private theorem finite_lists {α : Type*} {s : Set α} (hs : s.Finite) (k : ℕ) :
    {L : List α | L.length ≤ k ∧ ∀ x ∈ L, x ∈ s}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    intro L hL
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL.1)
  | succ k ih =>
    refine ((Set.finite_singleton []).union (hs.image2 List.cons ih)).subset ?_
    intro L hL
    cases L with
    | nil => exact Or.inl rfl
    | cons x L =>
      refine Or.inr ⟨x, hL.2 x (List.mem_cons_self ..), L, ⟨Nat.le_of_succ_le_succ hL.1, ?_⟩, rfl⟩
      exact fun y hy => hL.2 y (List.mem_cons_of_mem x hy)

def KernelRange (K : List Space → ℝ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ L : List Space, L.head? = some 0 → K L ≠ 0 →
    L.length ≤ k ∧ ∀ x ∈ L, sqLength crystalGram x ≤ R

def kernelCoeff (K : List Space → ℝ) (L : List Lattice) : ℝ :=
  if L.head? = some 0 then K (L.map embed) else 0

variable {K : List Space → ℝ} {k : ℕ} {R : ℝ}

theorem kernelCoeff_bounds (h : KernelRange K k R) (L : List Lattice)
    (hne : kernelCoeff K L ≠ 0) :
    L.head? = some 0 ∧ L.length ≤ k ∧ ∀ r ∈ L, sqLength crystalGram (embed r) ≤ R := by
  unfold kernelCoeff at hne
  split at hne
  next anchor =>
    have head : (L.map embed).head? = some 0 := by
      have zero : embed 0 = 0 := by funext i; simp [embed]
      simp [List.head?_map, anchor, zero]
    obtain ⟨len, bound⟩ := h _ head hne
    exact ⟨anchor, by simpa using len, fun r hr => bound _ (List.mem_map_of_mem hr)⟩
  next => exact (hne rfl).elim

theorem finite_kernel_support (h : KernelRange K k R) :
    {L : List Lattice | kernelCoeff K L ≠ 0}.Finite :=
  (finite_lists (finite_lattice_ball R) k).subset fun L hL => (kernelCoeff_bounds h L hL).2

def kernelTerms (h : KernelRange K k R) : Finset (List Lattice) :=
  (finite_kernel_support h).toFinset

theorem mem_kernelTerms (h : KernelRange K k R) (L : List Lattice) :
    L ∈ kernelTerms h ↔ kernelCoeff K L ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem kernelTerms_length (h : KernelRange K k R) (L : List Lattice)
    (hL : L ∈ kernelTerms h) : L.length ≤ k :=
  (kernelCoeff_bounds h L ((mem_kernelTerms h L).mp hL)).2.1

end
end PairLab.Physical
