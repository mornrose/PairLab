module

public import PairLab.SmoothShell
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
An ordered smooth window for an arbitrary lattice cluster. Its plateau
contains the target distance table. On lattice configurations, all other
tables lie outside the region where it can be nonzero.
-/
namespace PairLab.Smooth
open Geometry
open scoped ContDiff Classical
noncomputable section

variable {n : ℕ}

theorem sqDistance_smooth (i j : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → Space => sqLength crystalGram (x i - x j)) := by
  have coord (k : Fin 3) :
      ContDiff ℝ ∞ (fun x : Fin n → Space => (x i - x j) k) :=
    (contDiff_apply_apply ℝ i k).sub (contDiff_apply_apply ℝ j k)
  exact ((contDiff_const.mul ((coord 0).pow 2)).add
    (contDiff_const.mul ((coord 1).pow 2))).add (contDiff_const.mul ((coord 2).pow 2))

theorem tableError_smooth (p : Fin n → Lattice) : ContDiff ℝ ∞ (tableError p) := by
  unfold tableError
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (((sqDistance_smooth i j).sub contDiff_const).pow 2).div_const _

/-- A smooth transition from the plateau at error ≤ 1/2 to zero at error ≥ 1. -/
def window (p : Fin n → Lattice) (x : Fin n → Space) : ℝ :=
  Real.smoothTransition (2 - 2 * tableError p x)

theorem window_smooth (p : Fin n → Lattice) : ContDiff ℝ ∞ (window p) := by
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (tableError_smooth p)))

theorem window_bounds (p : Fin n → Lattice) (x : Fin n → Space) :
    0 ≤ window p x ∧ window p x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem window_plateau {p : Fin n → Lattice} {x : Fin n → Space}
    (h : tableError p x ≤ 1 / 2) : window p x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem window_ne_zero_iff {p : Fin n → Lattice} {x : Fin n → Space} :
    window p x ≠ 0 ↔ tableError p x < 1 := by
  rw [window, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le]
  constructor <;> intro h <;> linarith

theorem window_range (p : Fin n → Lattice) (x : Fin n → Space) (h : window p x ≠ 0)
    (i j : Fin n) : sqLength crystalGram (x i - x j) ≤ diameterBound p :=
  diameter_of_small (window_ne_zero_iff.mp h) i j

theorem window_invariant (p : Fin n → Lattice) (x y : Fin n → Space)
    (h : ∀ i j, sqLength crystalGram (x i - x j) = sqLength crystalGram (y i - y j)) :
    window p x = window p y := by
  simp only [window, tableError, h]

theorem window_lattice (p x : Fin n → Lattice) :
    window p (embed ∘ x) = if (∀ i j, sqLength crystalGram (embed (x i - x j)) =
      sqLength crystalGram (embed (p i - p j))) then 1 else 0 := by
  split
  next h =>
    apply window_plateau
    rw [error_zero (p := p) (x := x) h]
    norm_num
  next h =>
    by_contra hn
    exact h (lattice_of_small (window_ne_zero_iff.mp hn))

theorem exists_window {n : ℕ} [NeZero n] (p : Fin n → Lattice) :
    ∃ (W : (Fin n → Space) → ℝ) (R : ℝ),
      ContDiff ℝ ∞ W ∧ (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
      (∀ x, W x ≠ 0 → ∀ i j, sqLength crystalGram (x i - x j) ≤ R) ∧
      (∀ x y, (∀ i j, sqLength crystalGram (x i - x j) =
        sqLength crystalGram (y i - y j)) → W x = W y) ∧
      (∀ x : Fin n → Lattice, W (embed ∘ x) = if (∀ i j,
        sqLength crystalGram (embed (x i - x j)) =
        sqLength crystalGram (embed (p i - p j))) then 1 else 0) :=
  ⟨window p, diameterBound p, window_smooth p, window_bounds p, window_range p,
    window_invariant p, window_lattice p⟩

theorem reindex_smooth {m : ℕ} (W : (Fin n → Space) → ℝ) (h : ContDiff ℝ ∞ W)
    (σ : Fin n → Fin m) : ContDiff ℝ ∞ (fun x : Fin m → Space => W (x ∘ σ)) := by
  have pre : ContDiff ℝ ∞ (fun x : Fin m → Space => x ∘ σ) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ _ (σ i)
  exact h.comp pre

theorem sum_perm_smooth {n : ℕ} (W : (Fin n → Space) → ℝ) (h : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun x : Fin n → Space => (∑ σ : Equiv.Perm (Fin n), W (x ∘ σ)) / 8) := by
  apply ContDiff.div_const
  apply ContDiff.sum
  intro σ _
  exact reindex_smooth W h σ

end
end PairLab.Smooth
