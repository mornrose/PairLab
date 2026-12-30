module

public import PairLab.Range
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-!
Isolating squared lengths on the parent lattice. The gap is measured in
squared error of squared length, so the resulting discrepancy is a polynomial
in the coordinates of the moving cluster.
-/
namespace PairLab.Smooth
open Geometry
noncomputable section

private theorem far {a b : ℝ} (h : a + 1 ≤ b) : 1 ≤ (b - a) ^ 2 :=
  one_le_pow₀ (show 1 ≤ b - a by linarith)

/-- The extra candidate 1 covers all displacements outside the finite ball,
and keeps the minimum well-defined even when the ball is empty. -/
theorem exists_gap (a : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ r : Lattice,
      sqLength crystalGram (embed r) ≠ a → c ≤ (sqLength crystalGram (embed r) - a) ^ 2 := by
  let q (r : Lattice) := sqLength crystalGram (embed r)
  let S := {r : Lattice | q r ≤ a + 1 ∧ q r ≠ a}
  have hS : S.Finite :=
    (Physical.finite_lattice_ball (a + 1)).subset fun _ hr => hr.1
  let E : Set ℝ := insert 1 ((fun r => (q r - a) ^ 2) '' S)
  have hE : E.Finite := (hS.image _).insert 1
  have hone : (1 : ℝ) ∈ E := Or.inl rfl
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image E id hE ⟨1, hone⟩
  refine ⟨c, ?_, hmin 1 hone, ?_⟩
  · rcases hc with h | ⟨r, hr, h⟩
    · exact h.symm ▸ zero_lt_one
    · rw [← h]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2)
  · intro r hr
    rcases le_or_gt (q r) (a + 1) with h | h
    · exact hmin _ (Or.inr ⟨r, ⟨h, hr⟩, rfl⟩)
    · exact le_trans (hmin 1 hone) (far h.le)

def gap (a : ℝ) : ℝ := Classical.choose (exists_gap a)

theorem gap_pos (a : ℝ) : 0 < gap a := (Classical.choose_spec (exists_gap a)).1

variable {n : ℕ}

def target (p : Fin n → Lattice) (i j : Fin n) : ℝ :=
  sqLength crystalGram (embed (p i - p j))

def tableError (p : Fin n → Lattice) (x : Fin n → Space) : ℝ :=
  ∑ i, ∑ j, (sqLength crystalGram (x i - x j) - target p i j) ^ 2 / gap (target p i j)

def diameterBound (p : Fin n → Lattice) : ℝ :=
  (∑ i, ∑ j, |target p i j|) + 1

private theorem entry_le_sum (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (i j : Fin n) : f i j ≤ ∑ k, ∑ l, f k l := by
  refine le_trans (Finset.single_le_sum (f := f i) (fun l _ => hf i l) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum (f := fun k => ∑ l, f k l)
    (fun k _ => Finset.sum_nonneg fun l _ => hf k l) (Finset.mem_univ i)

theorem entry_small {p : Fin n → Lattice} {x : Fin n → Space} (h : tableError p x < 1)
    (i j : Fin n) :
    (sqLength crystalGram (x i - x j) - target p i j) ^ 2 < gap (target p i j) := by
  apply (div_lt_one (gap_pos _)).mp
  exact lt_of_le_of_lt (entry_le_sum
    (fun k l => (sqLength crystalGram (x k - x l) - target p k l) ^ 2 / gap (target p k l))
    (fun _ _ => div_nonneg (sq_nonneg _) (gap_pos _).le) i j) h

theorem diameter_of_small {p : Fin n → Lattice} {x : Fin n → Space}
    (h : tableError p x < 1) (i j : Fin n) :
    sqLength crystalGram (x i - x j) ≤ diameterBound p := by
  have he := (entry_small h i j).trans_le (Classical.choose_spec (exists_gap _)).2.1
  have hb : sqLength crystalGram (x i - x j) < target p i j + 1 :=
    lt_of_not_ge fun hfar => he.not_ge (far hfar)
  apply hb.le.trans
  exact add_le_add_left ((le_abs_self _).trans
    (entry_le_sum (fun k l => |target p k l|) (fun _ _ => abs_nonneg _) i j)) 1

theorem lattice_of_small {p x : Fin n → Lattice} (h : tableError p (embed ∘ x) < 1)
    (i j : Fin n) : sqLength crystalGram (embed (x i - x j)) = target p i j := by
  have he := entry_small h i j
  simp only [Function.comp_apply, ← embed_sub] at he
  by_contra hne
  exact he.not_ge ((Classical.choose_spec (exists_gap _)).2.2 _ hne)

theorem error_zero {p x : Fin n → Lattice}
    (h : ∀ i j, sqLength crystalGram (embed (x i - x j)) = target p i j) :
    tableError p (embed ∘ x) = 0 := by
  simp [tableError, ← embed_sub, h]

end
end PairLab.Smooth
