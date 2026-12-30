module

public import PairLab.Assembled
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
Finite occupancy windows in a possibly infinite coordinate space.
The mask applies only to the occupancy variables. A geometric penalty
is supplied by its separate numerical value and is never truncated.
-/

namespace PairLab.WindowInputs
open MvPolynomial Degree
open scoped Classical
noncomputable section

variable {U : Type*}

/-- Union of the finite exponent supports of the nonzero monomials. -/
def used (p : Poly U) : Finset U := p.support.biUnion fun d => d.support

theorem eval_agree (p : Poly U) {v w : U → ℝ} (agree : ∀ j ∈ used p, v j = w j) :
    eval v p = eval w p := by
  rw [eval_eq, eval_eq]
  apply Finset.sum_congr rfl
  intro d hd
  apply congrArg (p.coeff d * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [agree j (Finset.mem_biUnion.mpr ⟨d, hd, hj⟩)]

theorem eval_local (p : Poly U) :
    ∃ Q : Finset U, ∀ v w : U → ℝ, (∀ j ∈ Q, v j = w j) → eval v p = eval w p :=
  ⟨used p, fun _ _ h => eval_agree p h⟩

def mask (Q : Finset U) (v : U → ℝ) : U → ℝ := fun i => if i ∈ Q then v i else 0

theorem eval_mask {Q : Finset U} {p : Poly U} (hp : used p ⊆ Q) (v : U → ℝ) :
    eval (mask Q v) p = eval v p :=
  eval_agree p fun _ hi => ite_eq_left (hp hi)

/-- Keep any prescribed finite coordinates as well as all those needed
by the given family. Further enlargement is allowed. -/
def complete (base : Finset U) (family : Finset (Poly U)) : Finset U :=
  base ∪ family.biUnion used

theorem complete_eval {base Q : Finset U} {family : Finset (Poly U)}
    (cover : complete base family ⊆ Q) {p : Poly U} (hp : p ∈ family) (v : U → ℝ) :
    eval (mask Q v) p = eval v p :=
  eval_mask (fun _ hj => cover (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨p, hp, hj⟩))) v

def table (Q : Finset U) : Finset (U → ℝ) := Q.powerset.image available

def cube (Q : Finset U) : Set (U → ℝ) := Set.Icc 0 (available Q)

theorem compact_cube (Q : Finset U) : IsCompact (cube Q) := isCompact_Icc

theorem table_bits {Q : Finset U} {w : U → ℝ} (hw : w ∈ table Q) :
    (∀ j, w j = 0 ∨ w j = 1) ∧ ∀ j ∉ Q, w j = 0 := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hw
  have hs := Finset.mem_powerset.mp hS
  constructor
  · intro j
    unfold available
    split <;> simp
  · exact fun _ hj => ite_eq_right (fun h => hj (hs h))

theorem mask_mem_table {Q : Finset U} {v : U → ℝ} (bits : ∀ j ∈ Q, v j = 0 ∨ v j = 1) :
    mask Q v ∈ table Q := by
  refine Finset.mem_image.mpr ⟨Q.filter (fun j => v j = 1),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  funext j
  by_cases hj : j ∈ Q
  · rcases bits j hj with h | h <;> simp [mask, available, hj, h]
  · simp [mask, available, hj]

theorem mask_mem_cube {Q : Finset U} {v : U → ℝ} (bounds : ∀ j ∈ Q, v j ∈ Set.Icc (0 : ℝ) 1) :
    mask Q v ∈ cube Q := by
  constructor
  · intro j
    by_cases hj : j ∈ Q
    · exact (bounds j hj).1.trans_eq (ite_eq_left hj).symm
    · simp [mask, hj]
  · intro j
    by_cases hj : j ∈ Q
    · simpa only [mask, available, ite_eq_left hj] using (bounds j hj).2
    · simp [mask, available, hj]

theorem table_subset_cube (Q : Finset U) : (↑(table Q) : Set (U → ℝ)) ⊆ cube Q := by
  intro w hw
  obtain ⟨bits, off⟩ := table_bits hw
  have he : mask Q w = w := by
    funext i
    by_cases hi : i ∈ Q
    · exact ite_eq_left hi
    · rw [mask, ite_eq_right hi, off i hi]
  rw [← he]
  apply mask_mem_cube
  intro i _
  rcases bits i with h | h <;> simp [h]

theorem table_nonneg {P : Poly U} (hn : ∀ S : Finset U, 0 ≤ eval (available S) P)
    (Q : Finset U) : ∀ v ∈ table Q, 0 ≤ eval v P := by
  intro v hv
  obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hv
  exact hn S

/-- Nonnegativity on all finite binary supports already gives
nonnegativity on every Boolean vector, including infinite supports. -/
theorem boolean_nonneg {P : Poly U} (hn : ∀ S : Finset U, 0 ≤ eval (available S) P)
    (v : U → ℝ) (hv : ∀ j, v j = 0 ∨ v j = 1) : 0 ≤ eval v P := by
  rw [← eval_mask (Finset.Subset.refl (used P)) v]
  exact table_nonneg hn _ _ (mask_mem_table (fun j _ => hv j))

theorem finite_windows (base : Finset U) (family : Finset (Poly U)) :
    ∃ (Q : Finset U) (S : Finset (U → ℝ)) (K : Set (U → ℝ)),
      IsCompact K ∧ base ⊆ Q ∧ (↑S : Set (U → ℝ)) ⊆ K ∧
      (∀ p ∈ family, ∀ v, eval (mask Q v) p = eval v p) ∧
      (∀ v : U → ℝ, (∀ j ∈ Q, v j = 0 ∨ v j = 1) → mask Q v ∈ S) ∧
      (∀ w ∈ S, ∀ j, w j = 0 ∨ w j = 1) ∧
      (∀ P : Poly U, (∀ v : U → ℝ, (∀ j, v j = 0 ∨ v j = 1) → 0 ≤ eval v P) →
        ∀ w ∈ S, 0 ≤ eval w P) ∧
      ∀ v : U → ℝ, (∀ j ∈ Q, v j ∈ Set.Icc (0 : ℝ) 1) → mask Q v ∈ K := by
  let Q := complete base family
  exact ⟨Q, table Q, cube Q, compact_cube Q, Finset.subset_union_left, table_subset_cube Q,
    fun _ hp => complete_eval (Finset.Subset.refl Q) hp,
    fun _ hv => mask_mem_table hv, fun _ hw => (table_bits hw).1,
    fun _ hn w hw => hn w (table_bits hw).1, fun _ hv => mask_mem_cube hv⟩

/-! ## The finite family used by the frame certificate -/

variable {J B : Type*}

def signals (o : Degree.Orientation U J B) (h : ℕ) (P : Poly U) : Finset (Poly U) :=
  {P, o.poly o.pair, o.frozen h, o.normGap, o.innerGap} ∪
    (o.ball.image o.pair ∪ o.rows.image o.seed)

def queries (base : Finset U) (o : Degree.Orientation U J B) (h : ℕ) (P : Poly U) :=
  complete base (signals o h P)

theorem masked_values {base Q : Finset U} {o : Degree.Orientation U J B} {h : ℕ} {P : Poly U}
    (cover : queries base o h P ⊆ Q) (v : U → ℝ) :
    eval (mask Q v) P = eval v P ∧
    eval (mask Q v) (o.poly o.pair) = eval v (o.poly o.pair) ∧
    eval (mask Q v) (o.frozen h) = eval v (o.frozen h) ∧
    eval (mask Q v) o.normGap = eval v o.normGap ∧
    eval (mask Q v) o.innerGap = eval v o.innerGap ∧
    (∀ j ∈ o.ball, eval (mask Q v) (o.pair j) = eval v (o.pair j)) ∧
    (∀ b ∈ o.rows, eval (mask Q v) (o.seed b) = eval v (o.seed b)) := by
  have keep (p : Poly U) (hp : p ∈ signals o h P) := complete_eval cover hp v
  refine ⟨keep _ (by simp [signals]), keep _ (by simp [signals]), keep _ (by simp [signals]),
    keep _ (by simp [signals]), keep _ (by simp [signals]), ?_, ?_⟩
  · exact fun j hj => keep _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem o.pair hj)))
  · exact fun b hb => keep _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem o.seed hb)))

/-- Retain the measured geometric value separately. It need not be
determined by the mask, even when all the occupancy reads are Boolean. -/
theorem frame_mask {base Q : Finset U} {o : Degree.Orientation U J B} {h : ℕ} {P : Poly U}
    (cover : queries base o h P ⊆ Q) (v : U → ℝ) (w : Weights) (G : Poly U) :
    eval (mask Q v) (Degree.frame o h w (C (eval v G)) P) =
      eval v (Degree.frame o h w G P) := by
  obtain ⟨hp, ha, hf, hn, hj, _⟩ := masked_values cover v
  simp only [Degree.frame, map_add, map_mul, map_pow, eval_C, hp, ha, hf, hn, hj]

theorem accepts_mask {base Q : Finset U} {o : Degree.Orientation U J B} {h : ℕ} {P : Poly U}
    (cover : queries base o h P ⊆ Q) (v : U → ℝ) :
    (Penalty.fromOrientation o h P).accepts (mask Q v) ↔
      (Penalty.fromOrientation o h P).accepts v := by
  obtain ⟨hp, _, _, hn, hj, _⟩ := masked_values cover v
  simp only [Penalty.Signals.accepts, Penalty.fromOrientation, hp, hn, hj]

def inputs {X : Type} {h : ℕ} (Q : Finset X) (P : Poly X)
    (small : P.totalDegree ≤ selectorCost h)
    (hn : ∀ v : X → ℝ, (∀ j, v j = 0 ∨ v j = 1) → 0 ≤ eval v P)
    (m g : ℕ) (hm : 0 < m) (hg : 0 < g) (ε : ℝ) (he : 0 < ε) :
    Assembled.Inputs X h where
  P := P
  table := table Q
  compactSet := cube Q
  compact := compact_cube Q
  small := small
  nonneg := fun v hv => hn v (table_bits hv).1
  m := m
  g := g
  mpos := hm
  gpos := hg
  ε := ε
  εpos := he

theorem exists_for_selector (base : Finset U) (family : Finset (Poly U)) (P : Poly U)
    (hn : ∀ v : U → ℝ, (∀ j, v j = 0 ∨ v j = 1) → 0 ≤ eval v P) :
    ∃ (Q : Finset U) (S : Finset (U → ℝ)) (K : Set (U → ℝ)),
      IsCompact K ∧ base ⊆ Q ∧ (↑S : Set (U → ℝ)) ⊆ K ∧
      (∀ w ∈ S, 0 ≤ eval w P) ∧
      (∀ v, eval (mask Q v) P = eval v P) ∧
      (∀ p ∈ family, ∀ v, eval (mask Q v) p = eval v p) ∧
      (∀ v : U → ℝ, (∀ j ∈ Q, v j = 0 ∨ v j = 1) → mask Q v ∈ S) ∧
      ∀ v : U → ℝ, (∀ j ∈ Q, v j ∈ Set.Icc (0 : ℝ) 1) → mask Q v ∈ K := by
  obtain ⟨Q, S, K, hk, sub, sk, ev, bits, _, nn, bounds⟩ :=
    finite_windows base (insert P family)
  exact ⟨Q, S, K, hk, sub, sk, nn P hn, ev P (Finset.mem_insert_self ..),
    fun _ hp => ev _ (Finset.mem_insert_of_mem hp), bits, bounds⟩

end
end PairLab.WindowInputs
