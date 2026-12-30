module
public import PairLab.Graded
public import PairLab.Diagonal
public import PairLab.Labels
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A single right-coset construction for all valuation patterns. -/
namespace PairLab.Index
open Matrix Graded
open scoped Classical
noncomputable section
variable {G : Type} [Group G]

theorem dot (u x y : Witt.V) :
    Diagonal.diag (u 0) (u 1) (u 2) x y = x ⬝ᵥ (diagonal u *ᵥ y) := by
  simp [Diagonal.diag, dotProduct, mulVec_diagonal, Fin.sum_univ_succ]
  ring

theorem preserves {u : Witt.V} {A : M} (h : Aᵀ * diagonal u * A = diagonal u)
    (x y : Witt.V) :
    Diagonal.diag (u 0) (u 1) (u 2) (A *ᵥ x) (A *ᵥ y) =
    Diagonal.diag (u 0) (u 1) (u 2) x y := by
  rw [dot, dot, ← vecMul_transpose A x, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, h]

variable {u : Witt.V} (f : G →* M) (unit : ∀ i, u i ≠ 0)
    (iso : ∀ g, (f g)ᵀ * diagonal u * (f g) = diagonal u)

def wittAction : Labels.Action G where
  a := Diagonal.middle (u 0) (u 1) (u 2)
  unit := Diagonal.middle_ne (unit 0) (unit 1) (unit 2)
  act g x :=
    let T := Diagonal.changeBasis (u 0) (u 1) (u 2) (unit 0) (unit 2)
    T (f g *ᵥ T.symm x)
  one x := by simp
  mul g h x := by simp only [map_mul, LinearEquiv.symm_apply_apply, mulVec_mulVec]
  iso g := Diagonal.conjugate_preserves _ _ _ (unit 0) (unit 1) (unit 2) _
    (preserves (iso g))

theorem fifth (g : G) (hg : g ∈ (wittAction f unit iso).kernel) : f g ^ 5 = 1 := by
  let T := Diagonal.changeBasis (u 0) (u 1) (u 2) (unit 0) (unit 2)
  rw [← map_pow, ext_iff_mulVec]
  intro x
  have eq := congrFun ((wittAction f unit iso).fifth hg) (T x)
  change T (f (g^5) *ᵥ T.symm (T x)) = T x at eq
  rw [T.symm_apply_apply] at eq
  rw [one_mulVec]
  exact T.injective eq

section Integral
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
  {l : Levels} {c : Fin 3 → R}

/-- For a ternary integral representation preserving the diagonal form,
construct a subgroup with at most 48 right cosets. Every member reduces
to a matrix whose 25th power is the identity. -/
theorem index48 (ρ : R →+* F) (hc : ∀ i, ρ (c i) ≠ 0)
    (A : G →* Matrix (Fin 3) (Fin 3) R)
    (orth : ∀ g, (A g)ᵀ * weighted l 5 c * A g = weighted l 5 c) :
    ∃ (H : Subgroup G) (n : ℕ) (tag : G → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      (∀ g ∈ H, (ρ.mapMatrix (A g))^25 = 1) := by
  obtain ⟨φ,hφ⟩ := group_reduction ρ hc A orth
  have hu : ∀ i, (ρ ∘ c) i ≠ 0 := hc
  have hi := fun g => (hφ g).2.1
  let D := wittAction φ hu hi
  let E := Fintype.equivFin D.Tags
  refine ⟨D.kernel,Fintype.card D.Tags,E ∘ D.tag,D.count,
    E.surjective.comp D.onto,?_,?_⟩
  · intro g k
    simp only [Function.comp_apply, E.injective.eq_iff, D.coset]
  · intro g hg
    have h := (hφ g).2.2.2 (fifth φ hu hi g hg)
    rwa [map_pow, map_pow] at h

end Integral

end
end PairLab.Index
