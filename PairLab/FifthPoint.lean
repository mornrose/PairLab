module

public import PairLab.Geometry
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Eliminating nonrational orientations with a fifth point. Coordinates are taken in a basis
of the full period lattice. Four different integer parameters on the
moment curve in a single image coset force every matrix entry to be
rational. Neither orthogonality nor invertibility is needed here.
-/
namespace PairLab.FifthPoint
open Geometry
open scoped Matrix Classical
noncomputable section

abbrev Transform := Matrix (Fin 3) (Fin 3) ℝ

def RationalMatrix (A : Transform) : Prop :=
  ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j

def curve (t : ℤ) : Lattice := ![t, t ^ 2, t ^ 3]

theorem curve_injective : Function.Injective curve :=
  fun _ _ h => congrFun h 0

def cubic (a b c : ℝ) (t : ℤ) : ℝ :=
  a * t + b * (t : ℝ) ^ 2 + c * (t : ℝ) ^ 3

private def first (a b c : ℝ) (x y : ℤ) : ℝ :=
  a + b * ((x : ℝ) + y) + c * ((x : ℝ) ^ 2 + (x : ℝ) * y + (y : ℝ) ^ 2)

private def second (b c : ℝ) (x y z : ℤ) : ℝ :=
  b + c * ((x : ℝ) + y + z)

section DividedDifferences
variable {F : Subfield ℝ} {a b c d : ℝ} {x y z t : ℤ}

private theorem diff_mem {A B C : ℝ} (h : x ≠ y) (hA : A ∈ F) (hB : B ∈ F)
    (he : C * ((x : ℝ) - y) = A - B) : C ∈ F := by
  have hn : (x : ℝ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [(eq_div_iff hn).mpr he]
  exact F.div_mem (F.sub_mem hA hB) (F.sub_mem (F.intCast_mem x) (F.intCast_mem y))

private theorem first_mem (h : x ≠ y)
    (hx : cubic a b c x - d ∈ F) (hy : cubic a b c y - d ∈ F) :
    first a b c x y ∈ F :=
  diff_mem h hx hy (by unfold first cubic; ring)

private theorem second_mem (h : y ≠ z)
    (hy : first a b c x y ∈ F) (hz : first a b c x z ∈ F) :
    second b c x y z ∈ F :=
  diff_mem h hy hz (by unfold first second; ring)

/-- The common offset d can be any real number. It disappears in the
first divided difference. The conclusion holds for any real subfield. -/
theorem coefficients_of_four (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hx : cubic a b c x - d ∈ F) (hy : cubic a b c y - d ∈ F)
    (hz : cubic a b c z - d ∈ F) (ht : cubic a b c t - d ∈ F) :
    a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  have hxy' := first_mem hxy hx hy
  have hxyz := second_mem hyz hxy' (first_mem hxz hx hz)
  have hxyt := second_mem hyt hxy' (first_mem hxt hx ht)
  have hc : c ∈ F := diff_mem hzt hxyz hxyt (by unfold second; ring)
  have hsum := F.add_mem (F.intCast_mem x) (F.intCast_mem y)
  have hb : b ∈ F := by
    simpa only [second, add_sub_cancel_right] using
      F.sub_mem hxyz (F.mul_mem hc (F.add_mem hsum (F.intCast_mem z)))
  have hsq := F.add_mem (F.add_mem (F.pow_mem (F.intCast_mem x) 2)
    (F.mul_mem (F.intCast_mem x) (F.intCast_mem y))) (F.pow_mem (F.intCast_mem y) 2)
  refine ⟨?_, hb, hc⟩
  simpa only [first, add_sub_cancel_right] using
    F.sub_mem (F.sub_mem hxy' (F.mul_mem hc hsq)) (F.mul_mem hb hsum)

end DividedDifferences

theorem curve_apply (A : Transform) (i : Fin 3) (t : ℤ) :
    (A *ᵥ embed (curve t)) i = cubic (A i 0) (A i 1) (A i 2) t := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, embed, curve, cubic, add_assoc]

/-- The image lies in the single coset d + ℤ³. -/
def Hits (A : Transform) (d : Space) (t : ℤ) : Prop :=
  ∃ r : Lattice, A *ᵥ embed (curve t) = d + embed r

theorem rational_of_four {A : Transform} {d : Space} {x y z t : ℤ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hx : Hits A d x) (hy : Hits A d y) (hz : Hits A d z) (ht : Hits A d t) :
    RationalMatrix A := by
  intro i j
  let F := (Rat.castHom ℝ).fieldRange
  have hp (k : ℤ) (hk : Hits A d k) :
      cubic (A i 0) (A i 1) (A i 2) k - d i ∈ F := by
    obtain ⟨r, hr⟩ := hk
    rw [← curve_apply, hr, Pi.add_apply, add_sub_cancel_left]
    exact F.intCast_mem (r i)
  obtain ⟨ha, hb, hc⟩ := coefficients_of_four hxy hxz hxt hyz hyt hzt
    (hp _ hx) (hp _ hy) (hp _ hz) (hp _ ht)
  change A i j ∈ F
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

/-- One forbidden matrix and one coset exclude at most three parameters. -/
theorem at_most_three {A : Transform} (ha : ¬ RationalMatrix A) (d : Space) :
    ∃ S : Finset ℤ, S.card ≤ 3 ∧ ∀ t, Hits A d t → t ∈ S := by
  by_cases h₀ : ∀ t, Hits A d t → t ∈ (∅ : Finset ℤ)
  · exact ⟨∅, by simp, h₀⟩
  push Not at h₀
  obtain ⟨x, hx, _⟩ := h₀
  by_cases h₁ : ∀ t, Hits A d t → t ∈ ({x} : Finset ℤ)
  · exact ⟨{x}, by simp, h₁⟩
  push Not at h₁
  obtain ⟨y, hy, hy'⟩ := h₁
  have hxy : x ≠ y := Ne.symm (by simpa using hy')
  by_cases h₂ : ∀ t, Hits A d t → t ∈ ({x, y} : Finset ℤ)
  · exact ⟨{x, y}, by simp [hxy], h₂⟩
  push Not at h₂
  obtain ⟨z, hz, hz'⟩ := h₂
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
  have hxz := Ne.symm hz'.1
  have hyz := Ne.symm hz'.2
  refine ⟨{x, y, z}, by simp [hxy, hxz, hyz], ?_⟩
  intro t ht
  by_contra ht'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht'
  exact ha (rational_of_four hxy hxz (Ne.symm ht'.1) hyz
    (Ne.symm ht'.2.1) (Ne.symm ht'.2.2) hx hy hz ht)

theorem forbidden_finite (A : Transform) (d : Space) :
    {t | ¬ RationalMatrix A ∧ Hits A d t}.Finite := by
  by_cases ha : RationalMatrix A
  · simp [ha]
  obtain ⟨S, _, hS⟩ := at_most_three ha d
  exact S.finite_toSet.subset fun t ht => hS t ht.2

/-- Any prescribed finite list of matrices and real cosets can be used.
The parameter is arbitrarily large and avoids any finite list of old points. -/
theorem avoid_finite {M : Set Transform} {D : Set Space} {P : Set Lattice}
    (hM : M.Finite) (hD : D.Finite) (hP : P.Finite) (N : ℤ) :
    ∃ t : ℤ, N < t ∧ curve t ∉ P ∧
      ∀ A ∈ M, ∀ d ∈ D, Hits A d t → RationalMatrix A := by
  have hbad : (⋃ A ∈ M, ⋃ d ∈ D, {t | ¬ RationalMatrix A ∧ Hits A d t}).Finite :=
    hM.biUnion fun A _ => hD.biUnion fun d _ => forbidden_finite A d
  have hp : (curve ⁻¹' P).Finite := hP.preimage curve_injective.injOn
  obtain ⟨t, ht, h⟩ := (Set.Ioi_infinite N).exists_notMem_finite (hp.union hbad)
  refine ⟨t, ht, fun hmem => h (Or.inl hmem), ?_⟩
  intro A hA d hd hh
  by_contra ha
  exact h (Or.inr (Set.mem_biUnion hA (Set.mem_biUnion hd ⟨ha, hh⟩)))

/-- It suffices for X to be contained in finitely many lattice cosets.
No rationality assumption is made on any cell representative. -/
theorem periodic_fifth {M : Set Transform} {X R : Set Space} {P : Set Lattice}
    (hM : M.Finite) (hR : R.Finite)
    (cover : ∀ x ∈ X, ∃ a ∈ R, ∃ r : Lattice, x = a + embed r)
    (hP : P.Finite) (N : ℤ) :
    ∃ t : ℤ, N < t ∧ curve t ∉ P ∧
      ∀ A ∈ M, ∀ x ∈ X, x + A *ᵥ embed (curve t) ∈ X → RationalMatrix A := by
  obtain ⟨t, ht, hp, h⟩ := avoid_finite hM (hR.image2 (· - ·) hR) hP N
  refine ⟨t, ht, hp, ?_⟩
  intro A hA x hx hx'
  obtain ⟨a, ha, r, hr⟩ := cover x hx
  obtain ⟨b, hb, s, hs⟩ := cover _ hx'
  apply h A hA (b - a) ⟨b, hb, a, ha, rfl⟩
  refine ⟨s - r, ?_⟩
  rw [embed_sub]
  calc
    _ = (x + A *ᵥ embed (curve t)) - x := by abel
    _ = _ := by rw [hs, hr]; abel

def Fits (X F : Set Space) (A : Transform) (x : Space) : Prop :=
  ∀ y ∈ F, x + A *ᵥ y ∈ X

/-- Adding a new point to a frame containing zero eliminates all irrational
realizations in the admissible class. In the application F is a four-point
frame and the class is the orthogonal group of the physical Gram matrix. -/
theorem extend_frame {X R F : Set Space} {admissible : Set Transform}
    (hR : R.Finite) (cover : ∀ x ∈ X, ∃ a ∈ R, ∃ r : Lattice, x = a + embed r)
    (hF : F.Finite) (root : 0 ∈ F)
    (orientations : {A | A ∈ admissible ∧ ∃ x, Fits X F A x}.Finite) (N : ℤ) :
    ∃ t : ℤ, N < t ∧ embed (curve t) ∉ F ∧
      ∀ A ∈ admissible, ∀ x, Fits X (insert (embed (curve t)) F) A x → RationalMatrix A := by
  have hinj : Function.Injective embed := by
    intro u v h
    funext i
    exact_mod_cast (show (u i : ℝ) = v i from congrFun h i)
  obtain ⟨t, ht, fresh, h⟩ := periodic_fifth orientations hR cover
    (hF.preimage hinj.injOn) N
  refine ⟨t, ht, fresh, ?_⟩
  intro A hA x fit
  have old : Fits X F A x := fun y hy => fit y (Set.mem_insert_of_mem _ hy)
  have hx : x ∈ X := by simpa using old 0 root
  exact h A ⟨hA, x, old⟩ x hx (fit _ (Set.mem_insert _ _))

private theorem bounded_coset (d : Space) (C : ℝ) :
    {y : Space | (∃ r : Lattice, y = d + embed r) ∧ ∀ i, |y i| ≤ C}.Finite := by
  choose n hn using fun i => exists_int_gt (C + |d i|)
  have box : {r : Lattice | ∀ i, r i ∈ Set.Icc (-(n i)) (n i)}.Finite :=
    Set.Finite.pi' (t := fun i => Set.Icc (-(n i)) (n i)) fun _ => Set.finite_Icc _ _
  apply (box.image (fun r => d + embed r)).subset
  rintro _ ⟨⟨r, rfl⟩, hr⟩
  refine ⟨r, ?_, rfl⟩
  intro i
  have h : |(r i : ℝ)| ≤ n i := by
    have hi : |d i + (r i : ℝ)| ≤ C := hr i
    calc
      _ = |(d i + (r i : ℝ)) - d i| := by rw [add_sub_cancel_left]
      _ ≤ |d i + (r i : ℝ)| + |d i| := abs_sub _ _
      _ ≤ C + |d i| := add_le_add_left hi _
      _ ≤ _ := (hn i).le
  exact_mod_cast abs_le.mp h

theorem bounded_differences {X R : Set Space} (hR : R.Finite)
    (cover : ∀ x ∈ X, ∃ a ∈ R, ∃ r : Lattice, x = a + embed r) (C : ℝ) :
    {y : Space | (∃ x ∈ X, x + y ∈ X) ∧ ∀ i, |y i| ≤ C}.Finite := by
  apply ((hR.image2 (· - ·) hR).biUnion (fun d _ => bounded_coset d C)).subset
  rintro y ⟨⟨x, hx, hy⟩, hbound⟩
  obtain ⟨a, ha, r, hr⟩ := cover x hx
  obtain ⟨b, hb, s, hs⟩ := cover _ hy
  refine Set.mem_biUnion (x := b - a) ⟨b, hb, a, ha, rfl⟩ ⟨⟨s - r, ?_⟩, hbound⟩
  rw [embed_sub]
  calc
    _ = (x + y) - x := by abel
    _ = _ := by rw [hs, hr]; abel

/-- F separates linear maps when it contains a basis. Each admissible
image of each frame vector only needs a coordinate bound, as follows
from preservation of a positive definite form. -/
theorem finite_orientations {X R F : Set Space} {admissible : Set Transform}
    (hR : R.Finite) (cover : ∀ x ∈ X, ∃ a ∈ R, ∃ r : Lattice, x = a + embed r)
    (hF : F.Finite) (root : 0 ∈ F)
    (span : ∀ A B : Transform, (∀ v ∈ F, A *ᵥ v = B *ᵥ v) → A = B)
    (bounded : ∀ v ∈ F, ∃ C : ℝ, ∀ A ∈ admissible, ∀ i, |(A *ᵥ v) i| ≤ C) :
    {A | A ∈ admissible ∧ ∃ x, Fits X F A x}.Finite := by
  let : Finite F := hF.to_subtype
  choose c hc using fun v : F => bounded v.val v.property
  let φ (A : Transform) (v : F) := A *ᵥ v.val
  have hi : Function.Injective φ :=
    fun A B h => span A B fun v hv => congrFun h ⟨v, hv⟩
  have hp := Set.Finite.pi' (fun v : F => bounded_differences hR cover (c v))
  apply (hp.preimage hi.injOn).subset
  rintro A ⟨ha, x, hx⟩ v
  exact ⟨⟨x, by simpa using hx 0 root, hx _ v.property⟩, hc v A ha⟩

/-- The new point is in X, distinct from the old frame, and every
admissible realization of the extended frame has rational linear part. -/
theorem fifth_point {X R F : Set Space} {admissible : Set Transform}
    (hR : R.Finite) (cover : ∀ x ∈ X, ∃ a ∈ R, ∃ r : Lattice, x = a + embed r)
    (periods : ∀ r, embed r ∈ X) (hF : F.Finite) (root : 0 ∈ F) (inside : F ⊆ X)
    (span : ∀ A B : Transform, (∀ v ∈ F, A *ᵥ v = B *ᵥ v) → A = B)
    (bounded : ∀ v ∈ F, ∃ C : ℝ, ∀ A ∈ admissible, ∀ i, |(A *ᵥ v) i| ≤ C) (N : ℤ) :
    ∃ t : ℤ, N < t ∧ embed (curve t) ∉ F ∧ insert (embed (curve t)) F ⊆ X ∧
      ∀ A ∈ admissible, ∀ x, Fits X (insert (embed (curve t)) F) A x → RationalMatrix A := by
  obtain ⟨t, ht, fresh, h⟩ := extend_frame hR cover hF root
    (finite_orientations hR cover hF root span bounded) N
  exact ⟨t, ht, fresh, Set.insert_subset (periods _) inside, h⟩

end
end PairLab.FifthPoint
