module
public import PairLab.Orientation
public import PairLab.Degree
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace PairLab.Realization
open Orientation MvPolynomial
open scoped Classical
noncomputable section

variable {G X B I : Type*} [Group G] [AddGroup X] [MulAction G X] [Fintype B]
variable {D : B → Set X} {p : I → G} {u w : X} {m : ℕ}

abbrev Word (G X : Type*) (m : ℕ) := G × {l : List X // l.length ≤ m}

def reading (D : B → Set X) (p : I → G) (u w : X) (b : Word G X m) (i : I) : ℚ :=
  (b.2.val.map fun a => read D a (p i)).prod * seed D u w b.1 (p i)

theorem as_span :
    filters D u w p m = Submodule.span ℚ (Set.range (reading (m := m) D p u w)) := by
  unfold filters
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨s,l,hl,h⟩
    exact ⟨(s,⟨l,hl⟩),(funext h).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b.1,b.2.val,b.2.property,fun _ => rfl⟩

def synthesize (q : X → Degree.Poly X) (t : G → Degree.Poly X)
    (c : Word G X m →₀ ℚ) (ref : X → ℝ) (ball : Finset X) :
    Degree.Orientation X X (Word G X m) where
  rows := c.support
  coeff b := c b
  seed b := t b.1
  word b := b.2.val
  pair := q
  base := ref
  ball := ball

omit [Group G] [AddGroup X] [MulAction G X] in
theorem synthesize_valid (q : X → Degree.Poly X) (t : G → Degree.Poly X)
    (c : Word G X m →₀ ℚ) (ref : X → ℝ) (ball : Finset X)
    (hq : ∀ a, (q a).totalDegree ≤ 2) (ht : ∀ s, (t s).totalDegree ≤ 3) :
    (synthesize q t c ref ball).Valid 2 (m+1) :=
  ⟨hq,fun b _ => ht b.1, fun b _ => b.2.property⟩

theorem evaluate (q : X → Degree.Poly X) (t : G → Degree.Poly X)
    (c : Word G X m →₀ ℚ) (ref : X → ℝ) (ball : Finset X) (v : X → ℝ)
    (i : I) (hq : ∀ a, eval v (q a) = (read D a (p i) : ℝ))
    (ht : ∀ s, eval v (t s) = (seed D u w s (p i) : ℝ)) :
    eval v ((synthesize q t c ref ball).poly q) =
      ((c.sum fun b a => a • reading D p u w b) i : ℚ) := by
  simp only [synthesize, Degree.Orientation.poly, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_list_prod, eval_C,
    List.map_map,Function.comp_def, hq, ht, reading]
  push_cast
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm ((seed D u w b.1 (p i)) : ℝ)]
  simp only [List.map_map, Function.comp_def]

/-- The same coefficients give a polynomial on arbitrary readouts, degree
at most 49, and a frozen polynomial of degree at most three. Only finitely
many displacement queries occur, even for an infinite displacement type. -/
theorem materialize {Y : I → ℚ} (span : Y ∈ filters D u w p m) (hm : m ≤ 23)
    {q : X → Degree.Poly X} {t : G → Degree.Poly X}
    (hq : ∀ a, (q a).totalDegree ≤ 2) (ht : ∀ s, (t s).totalDegree ≤ 3)
    (v : I → X → ℝ)
    (eq : ∀ i a, eval (v i) (q a) = (read D a (p i) : ℝ))
    (et : ∀ i s, eval (v i) (t s) = (seed D u w s (p i) : ℝ)) :
    ∃ o : Degree.Orientation X X (Word G X m),
      o.Valid 2 (m+1) ∧ (∀ j, o.pair j = q j) ∧
      (∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball) ∧
      (∀ j, o.base j = (pair D j : ℝ)) ∧
      (o.poly o.pair).totalDegree ≤ 49 ∧ (o.frozen 2).totalDegree ≤ 3 ∧
      ∀ i, eval (v i) (o.poly o.pair) = (Y i : ℝ) := by
  rw [as_span, Finsupp.mem_span_range_iff_exists_finsupp] at span
  obtain ⟨c,hc⟩ := span
  let ball := c.support.biUnion fun b => b.2.val.toFinset
  let ref := fun j => (pair D j : ℝ)
  let o := synthesize q t c ref ball
  have ho := synthesize_valid q t c ref ball hq ht
  refine ⟨o,ho,fun _ => rfl,?_,fun _ => rfl,?_,o.frozen_le ho,?_⟩
  · exact fun b hb j hj => Finset.mem_biUnion.mpr ⟨b,hb,List.mem_toFinset.mpr hj⟩
  · refine (o.orient_le ho).trans ?_
    simp only [Degree.orientCost, Degree.seedCost, ite_true]
    omega
  · intro i
    exact (evaluate q t c ref ball (v i) i (eq i) (et i)).trans (by rw [hc])

end
end PairLab.Realization
