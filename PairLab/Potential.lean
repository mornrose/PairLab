module

public import PairLab.Energy

@[expose] public section

/-!
A finite-range interaction restricted to the parent lattice has only finitely
many nonzero ordered lists once a particle is anchored at zero.
Combinatorial factors and repeated representatives can be absorbed in the coefficients.
-/
namespace PairLab.Physical
open Geometry
noncomputable section

/-- Finitely supported coefficients on anchored clusters. The kernel may include
zeros and may be nonsymmetric in the list indices. -/
structure Potential where
  coeff : List Lattice → ℝ
  terms : Finset (List Lattice)
  support : ∀ L, L ∈ terms ↔ coeff L ≠ 0
  invariant : ∀ g : Lattice → Lattice, g 0 = 0 →
    (∀ u v, sqLength crystalGram (embed (g u - g v)) = sqLength crystalGram (embed (u - v))) →
    ∀ L, coeff (L.map g) = coeff L

theorem flip_isometry (x y z : Bool) (u v : Lattice) :
    sqLength crystalGram (embed (flip x y z u - flip x y z v)) =
    sqLength crystalGram (embed (u - v)) := by
  have h (a : Bool) (r s : ℤ) :
      (((negIf a r - negIf a s : ℤ) : ℝ))^2 = (((r - s : ℤ) : ℝ))^2 := by
    cases a <;> simp [negIf]
    ring
  unfold sqLength embed
  simp only [Pi.sub_apply]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (crystalGram 0 * ·) (h x (u 0) (v 0)))
    (congrArg (crystalGram 1 * ·) (h y (u 1) (v 1))))
    (congrArg (crystalGram 2 * ·) (h z (u 2) (v 2)))

theorem flip_twice (x y z : Bool) : Function.Involutive (flip x y z) := by
  have h (a : Bool) (r : ℤ) : negIf a (negIf a r) = r := by cases a <;> simp [negIf]
  intro r
  funext i
  fin_cases i
  · exact h x (r 0)
  · exact h y (r 1)
  · exact h z (r 2)

theorem Potential.stable (P : Potential) :
    Stable (fun i : P.terms => P.coeff i.val) (fun i : P.terms => i.val) := by
  intro x y z
  have fix : flip x y z 0 = 0 := by
    funext k
    fin_cases k <;> simp [flip, negIf]
  have he := P.invariant _ fix (flip_isometry x y z)
  let f : P.terms → P.terms := fun i =>
    ⟨i.val.map (flip x y z), (P.support _).mpr (by rw [he]; exact (P.support _).mp i.property)⟩
  have hi : Function.Involutive f := by
    intro i
    apply Subtype.ext
    change (i.val.map (flip x y z)).map (flip x y z) = i.val
    simp only [List.map_map, (flip_twice x y z).comp_self, List.map_id_fun, id_eq]
  exact ⟨hi.toPerm, fun i => ⟨he i.val, rfl⟩⟩

def Potential.value (P : Potential) (δ : Bool) : ℝ :=
  perParticle (fun i : P.terms => P.coeff i.val) (fun i : P.terms => i.val) δ

def Potential.orderLE (P : Potential) (k : ℕ) : Prop := ∀ L ∈ P.terms, L.length ≤ k

theorem no_selection (P : Potential) (k : P.orderLE 31) : P.value false = P.value true :=
  perParticle_equal _ _ P.stable (fun i => k i.val i.property)

theorem at_least_32 (P : Potential) (separates : P.value false ≠ P.value true) :
    ∃ L ∈ P.terms, 32 ≤ L.length := by
  by_contra! small
  exact separates (no_selection P fun L h => Nat.le_of_lt_succ (small L h))

end
end PairLab.Physical
