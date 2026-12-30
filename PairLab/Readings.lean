module

public import PairLab.Orientation
public import PairLab.Degree

@[expose] public section

/-!
Realizing the readings in a common period cell. Each exact view
enumerates the same number of translates of each root in the common cell.
The endpoint of an offset need not be in that cell.
-/

namespace PairLab.Readings
open MvPolynomial
open scoped Classical
noncomputable section

variable {G X B I : Type*} [Group G] [AddCommGroup X] [DistribMulAction G X] [Fintype B]

/-- The common root pool Z may contain sites vacant in a given view.
The enumeration is of occupied roots only. The last field specifies
pointwise occupancy, independently of any pair or triple count. -/
structure CommonCell (D : B → Set X) (p : I → G) (v : I → X → ℝ) where
  Z : Finset X
  k : ℕ
  positive : 0 < k
  root : I → B × Fin k → X
  inj : ∀ i, Function.Injective (root i)
  inside : ∀ i t, root i t ∈ Z
  occupied : ∀ i t, v i (root i t) = 1
  exhaustive : ∀ i z, z ∈ Z → v i z ≠ 0 → ∃ t, root i t = z
  offset : ∀ i t a, v i (root i t + a) = if (p i)⁻¹ • a ∈ D t.1 then 1 else 0

variable {D : B → Set X} {p : I → G} {v : I → X → ℝ}

namespace CommonCell
variable (H : CommonCell D p v)

/-- Normalization by k exactly cancels the multiplicity of each root.
Vacant sites cost nothing because the root factor is retained. -/
theorem root_sum (i : I) (f : X → ℝ) (test : B → Prop) [DecidablePred test]
    (hf : ∀ t, f (H.root i t) = if test t.1 then 1 else 0) :
    (H.k : ℝ)⁻¹ * (∑ z ∈ H.Z, v i z * f z) = (Finset.univ.filter test).card := by
  have hs : Finset.univ.image (H.root i) ⊆ H.Z := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact H.inside i t
  rw [← Finset.sum_subset hs, Finset.sum_image (H.inj i).injOn]
  · have hk : (H.k : ℝ) ≠ 0 := (Nat.cast_pos.mpr H.positive).ne'
    simp only [H.occupied, one_mul, hf, Fintype.sum_prod_type, Finset.natCast_card_filter]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change (H.k : ℝ)⁻¹ * (∑ _ : Fin H.k, if test b then (1 : ℝ) else 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hk]
  · intro z hz hn
    have hv : v i z = 0 := by
      by_contra h
      obtain ⟨t, ht⟩ := H.exhaustive i z hz h
      exact hn (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
    rw [hv, zero_mul]

def pairPoly (a : X) : Degree.Poly X :=
  C ((H.k : ℝ)⁻¹) * ∑ z ∈ H.Z, MvPolynomial.X z * MvPolynomial.X (z + a)

def triplePoly (a b : X) : Degree.Poly X :=
  C ((H.k : ℝ)⁻¹) * ∑ z ∈ H.Z, MvPolynomial.X z *
    (MvPolynomial.X (z + a) * MvPolynomial.X (z + b))

def seedPoly (u w : X) (s : G) : Degree.Poly X :=
  H.triplePoly (s • u) (s • w) + H.triplePoly (-(s • u)) (-(s • w))

section
omit [Fintype B]

theorem pair_degree (a : X) : (H.pairPoly a).totalDegree ≤ 2 := by
  refine (Degree.scale_le _ _).trans (totalDegree_finsetSum_le ?_)
  intro z _
  exact (totalDegree_mul _ _).trans (by simp)

theorem triple_degree (a b : X) : (H.triplePoly a b).totalDegree ≤ 3 := by
  refine (Degree.scale_le _ _).trans (totalDegree_finsetSum_le ?_)
  intro z _
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (d := 2) (totalDegree_X _).le ?_)
  exact (totalDegree_mul _ _).trans (by simp)

theorem seed_degree (u w : X) (s : G) : (H.seedPoly u w s).totalDegree ≤ 3 :=
  (totalDegree_add _ _).trans (max_le (H.triple_degree ..) (H.triple_degree ..))

end

theorem pair_eval (i : I) (a : X) :
    eval (v i) (H.pairPoly a) = (Orientation.read D a (p i) : ℝ) := by
  simp only [pairPoly, map_mul, eval_C, map_sum, eval_X,
    Orientation.read, Orientation.pair, Rat.cast_natCast]
  exact H.root_sum i (fun z => v i (z + a)) (fun b => (p i)⁻¹ • a ∈ D b)
    (fun t => H.offset i t a)

theorem triple_eval (i : I) (a b : X) :
    eval (v i) (H.triplePoly a b) =
      (Orientation.triple D ((p i)⁻¹ • a) ((p i)⁻¹ • b) : ℝ) := by
  simp only [triplePoly, map_mul, eval_C, map_sum, eval_X,
    Orientation.triple, Rat.cast_natCast]
  refine H.root_sum i (fun z => v i (z + a) * v i (z + b))
    (fun t => (p i)⁻¹ • a ∈ D t ∧ (p i)⁻¹ • b ∈ D t) ?_
  intro t
  rw [H.offset, H.offset]
  split_ifs <;> simp_all

theorem seed_eval (u w : X) (i : I) (s : G) :
    eval (v i) (H.seedPoly u w s) = (Orientation.seed D u w s (p i) : ℝ) := by
  simp only [seedPoly, map_add, triple_eval, Orientation.seed, Orientation.symTriple,
    Rat.cast_add, mul_smul, smul_neg]

end CommonCell

theorem realize (D : B → Set X) (p : I → G) (u w : X) (v : I → X → ℝ)
    (H : CommonCell D p v) :
    ∃ (q : X → Degree.Poly X) (t : G → Degree.Poly X),
      (∀ a, (q a).totalDegree ≤ 2) ∧ (∀ s, (t s).totalDegree ≤ 3) ∧
      (∀ i a, eval (v i) (q a) = (Orientation.read D a (p i) : ℝ)) ∧
      (∀ i s, eval (v i) (t s) = (Orientation.seed D u w s (p i) : ℝ)) :=
  ⟨H.pairPoly, H.seedPoly u w, H.pair_degree, H.seed_degree u w, H.pair_eval, H.seed_eval u w⟩

end
end PairLab.Readings
