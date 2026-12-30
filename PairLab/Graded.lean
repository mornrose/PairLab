module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Projection to diagonal blocks for the reduction modulo five.
Levels may be repeated, unordered, or separated by arbitrary gaps. -/

namespace PairLab.Graded
open Matrix
noncomputable section

abbrev F := ZMod 5
abbrev M := Matrix (Fin 3) (Fin 3) F
abbrev Levels := Fin 3 → ℕ

def Lower (l : Levels) (A : M) : Prop := ∀ i j, l i < l j → A i j = 0

def grade (l : Levels) (A : M) : M :=
  Matrix.of fun i j => if l i = l j then A i j else 0

variable {l : Levels} {A B : M}

theorem grade_apply (l : Levels) (A : M) (i j : Fin 3) :
    grade l A i j = if l i = l j then A i j else 0 := rfl

theorem lower_one (l : Levels) : Lower l 1 := by
  intro i j h
  exact Matrix.one_apply_ne (fun e => h.ne (congrArg l e))

@[simp] theorem grade_one (l : Levels) : grade l 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [grade_apply, Matrix.one_apply, h]

@[simp] theorem grade_grade (l : Levels) (A : M) : grade l (grade l A) = grade l A := by
  ext i j
  by_cases h : l i = l j <;> simp [grade_apply, h]

theorem Lower.mul (ha : Lower l A) (hb : Lower l B) : Lower l (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : l i < l k
  · rw [ha _ _ h, zero_mul]
  · rw [hb k j (by omega), mul_zero]

theorem grade_mul (ha : Lower l A) (hb : Lower l B) :
    grade l (A * B) = grade l A * grade l B := by
  ext i j
  rw [grade_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases h : l i = l j
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy (l i) (l k) with lt | eq | gt
    · simp [grade_apply, ha i k lt]
    · simp [grade_apply, eq, ← h]
    · simp [grade_apply, hb k j (by omega)]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : l i = l k
    · simp [grade_apply, show l k ≠ l j by omega]
    · simp [grade_apply, hik]

theorem Lower.pow (ha : Lower l A) (n : ℕ) : Lower l (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact lower_one l
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem grade_pow (ha : Lower l A) (n : ℕ) : grade l (A ^ n) = (grade l A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, grade_mul (ha.pow n) ha, ih, pow_succ]

private theorem no_chain {i j k m : Fin 3}
    (h₁ : l i > l j) (h₂ : l j > l k) (h₃ : l k > l m) : False := by
  have ij : i ≠ j := fun e => h₁.ne' (congrArg l e)
  have ik : i ≠ k := fun e => (lt_trans h₂ h₁).ne' (congrArg l e)
  have im : i ≠ m := fun e => (lt_trans h₃ (lt_trans h₂ h₁)).ne' (congrArg l e)
  have jk : j ≠ k := fun e => h₂.ne' (congrArg l e)
  have jm : j ≠ m := fun e => (lt_trans h₃ h₂).ne' (congrArg l e)
  have km : k ≠ m := fun e => h₃.ne' (congrArg l e)
  omega

theorem strict_cube (h : ∀ i j, l i ≤ l j → A i j = 0) : A ^ 3 = 0 := by
  ext i m
  rw [pow_succ A 2, pow_two, Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h₁ : l i ≤ l j
  · rw [h _ _ h₁, zero_mul, zero_mul]
  by_cases h₂ : l j ≤ l k
  · rw [h _ _ h₂, mul_zero, zero_mul]
  by_cases h₃ : l k ≤ l m
  · rw [h _ _ h₃, mul_zero]
  exact (no_chain (lt_of_not_ge h₁) (lt_of_not_ge h₂) (lt_of_not_ge h₃)).elim

theorem kernel_cube (ha : Lower l A) (hg : grade l A = 1) : (A - 1) ^ 3 = 0 := by
  apply strict_cube (l := l)
  intro i j hij
  rw [Matrix.sub_apply, sub_eq_zero]
  rcases hij.eq_or_lt with h | h
  · simpa only [grade_apply, ite_eq_left h] using congrArg (fun C : M => C i j) hg
  · rw [ha i j h, lower_one l i j h]

private theorem matrix_char : CharP M 5 where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      apply (CharP.cast_eq_zero_iff F 5 n).mp
      simpa [Matrix.natCast_apply] using congrArg (fun C : M => C 0 0) h
    · intro h
      ext i j
      simp [Matrix.natCast_apply, (CharP.cast_eq_zero_iff F 5 n).mpr h]

theorem kernel_pow_five (ha : Lower l A) (hg : grade l A = 1) : A ^ 5 = 1 := by
  have hc : CharP M 5 := matrix_char
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : (A - 1) ^ 5 = 0 := by
    rw [pow_add (A - 1) 3 2, kernel_cube ha hg, zero_mul]
  rwa [sub_pow_char_of_commute 5 (Commute.one_right A), one_pow, sub_eq_zero] at h

theorem pow_twentyfive (ha : Lower l A) (hg : (grade l A) ^ 5 = 1) : A ^ 25 = 1 := by
  rw [show (25 : ℕ) = 5 * 5 by rfl, pow_mul]
  exact kernel_pow_five (ha.pow 5) ((grade_pow ha 5).trans hg)

def gradeHom {G : Type*} [Monoid G] (f : G →* M) (lower : ∀ g, Lower l (f g)) :
    G →* M where
  toFun g := grade l (f g)
  map_one' := by rw [map_one, grade_one]
  map_mul' g k := by rw [map_mul, grade_mul (lower g) (lower k)]

theorem gradeHom_apply {G : Type*} [Monoid G] (f : G →* M)
    (lower : ∀ g, Lower l (f g)) (g : G) :
    gradeHom f lower g = grade l (f g) := rfl

/-! Reduction of a diagonal form with arbitrary nonnegative valuations.
The domain R may be the 5-local integers. Here π is nonzero in R and
zero in the residue field, and each unit weight has nonzero residue. -/

section Reduction

variable {R : Type*} [CommRing R] [IsDomain R]
  {π : R} {u : Fin 3 → R} {A B : Matrix (Fin 3) (Fin 3) R}

def weighted (l : Levels) (π : R) (u : Fin 3 → R) :=
  diagonal (fun i => π ^ l i * u i)

omit [IsDomain R] in
private theorem entry_relation (adj : Aᵀ * weighted l π u = weighted l π u * B)
    (i j : Fin 3) :
    π ^ l i * (A i j * u i) = π ^ l j * (u j * B j i) := by
  have h := congrArg (fun C : Matrix (Fin 3) (Fin 3) R => C j i) adj
  simp only [weighted, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at h
  calc
    _ = A i j * (π ^ l i * u i) := by ring
    _ = _ := h.trans (mul_assoc _ _ _)

theorem lower_reduction (ρ : R →+* F) (nz : π ≠ 0) (red : ρ π = 0)
    (unit : ∀ i, ρ (u i) ≠ 0)
    (adj : Aᵀ * weighted l π u = weighted l π u * B) : Lower l (ρ.mapMatrix A) := by
  intro i j lt
  have h := entry_relation adj i j
  rw [show l j = l i + (l j - l i) from (Nat.add_sub_of_le lt.le).symm,
    pow_add, mul_assoc (π ^ l i) (π ^ (l j - l i))] at h
  have he := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ nz) h)
  simp only [map_mul, map_pow, red, zero_pow (Nat.sub_pos_of_lt lt).ne', zero_mul] at he
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (mul_eq_zero.mp he).resolve_right (unit i)

theorem grade_adjoint (ρ : R →+* F) (nz : π ≠ 0)
    (adj : Aᵀ * weighted l π u = weighted l π u * B) :
    (grade l (ρ.mapMatrix A))ᵀ * diagonal (ρ ∘ u) =
      diagonal (ρ ∘ u) * grade l (ρ.mapMatrix B) := by
  ext j i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, grade_apply, grade_apply]
  by_cases eq : l i = l j
  · rw [ite_eq_left eq, ite_eq_left eq.symm]
    have h := entry_relation adj i j
    rw [eq] at h
    have he := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ nz) h)
    rw [map_mul, map_mul] at he
    exact he
  · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), zero_mul, mul_zero]

/-- No triangularity is assumed upstairs. It follows for both reductions
from the adjoint relation, obtained using the inverse over R. The associated
graded form retains the unit weights even on the positive levels. -/
theorem reduce_orthogonal (ρ : R →+* F) (nz : π ≠ 0) (red : ρ π = 0)
    (unit : ∀ i, ρ (u i) ≠ 0) (ab : A * B = 1) (ba : B * A = 1)
    (orth : Aᵀ * weighted l π u * A = weighted l π u) :
    Lower l (ρ.mapMatrix A) ∧ Lower l (ρ.mapMatrix B) ∧
      (grade l (ρ.mapMatrix A))ᵀ * diagonal (ρ ∘ u) * grade l (ρ.mapMatrix A) =
        diagonal (ρ ∘ u) := by
  have adj : Aᵀ * weighted l π u = weighted l π u * B := by
    have h := congrArg (fun C => C * B) orth
    rwa [mul_assoc (Aᵀ * _) A B, ab, mul_one] at h
  have back : Bᵀ * weighted l π u = weighted l π u * A := by
    have h := congrArg Matrix.transpose adj.symm
    simpa only [Matrix.transpose_mul, weighted, Matrix.diagonal_transpose,
      Matrix.transpose_transpose] using h
  have ha := lower_reduction ρ nz red unit adj
  have hb := lower_reduction ρ nz red unit back
  refine ⟨ha, hb, ?_⟩
  rw [grade_adjoint ρ nz adj, mul_assoc, ← grade_mul hb ha, ← map_mul, ba, map_one,
    grade_one, mul_one]

theorem reduce_five [CharZero R] (ρ : R →+* F)
    (unit : ∀ i, ρ (u i) ≠ 0) (ab : A * B = 1) (ba : B * A = 1)
    (orth : Aᵀ * weighted l 5 u * A = weighted l 5 u) :
    Lower l (ρ.mapMatrix A) ∧ Lower l (ρ.mapMatrix B) ∧
      (grade l (ρ.mapMatrix A))ᵀ * diagonal (ρ ∘ u) * grade l (ρ.mapMatrix A) =
        diagonal (ρ ∘ u) := by
  have nz : (5 : R) ≠ 0 := by exact_mod_cast (by decide : (5 : ℕ) ≠ 0)
  have red : ρ 5 = 0 := by rw [map_ofNat]; decide
  exact reduce_orthogonal ρ nz red unit ab ba orth

/-- The block projection for an entire group representation. Both inverse
identities come from the group law. No surjectivity of reduction is used. -/
theorem group_reduction [CharZero R] {G : Type*} [Group G] (ρ : R →+* F)
    (unit : ∀ i, ρ (u i) ≠ 0) (f : G →* Matrix (Fin 3) (Fin 3) R)
    (orth : ∀ g, (f g)ᵀ * weighted l 5 u * f g = weighted l 5 u) :
    ∃ φ : G →* M, ∀ g,
      φ g = grade l (ρ.mapMatrix (f g)) ∧
      (φ g)ᵀ * diagonal (ρ ∘ u) * φ g = diagonal (ρ ∘ u) ∧
      (φ g = 1 → ρ.mapMatrix (f (g ^ 5)) = 1) ∧
      ((φ g) ^ 5 = 1 → ρ.mapMatrix (f (g ^ 25)) = 1) := by
  have reduce (g : G) := reduce_five ρ unit
    (show f g * f g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    (show f g⁻¹ * f g = 1 by rw [← map_mul, inv_mul_cancel, map_one]) (orth g)
  let down : G →* M := ρ.mapMatrix.toMonoidHom.comp f
  have lower (g : G) : Lower l (down g) := (reduce g).1
  refine ⟨gradeHom down lower, fun g => ⟨rfl, (reduce g).2.2, ?_, ?_⟩⟩
  · intro h
    rw [map_pow, map_pow]
    exact kernel_pow_five (lower g) h
  · intro h
    rw [map_pow, map_pow]
    exact pow_twentyfive (lower g) h

end Reduction
end
end PairLab.Graded
