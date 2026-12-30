module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
From occupancy degree to the number of distinct particles in each term.

At a fixed ordered frame all window weights are real coefficients.
Readouts are sums over particle labels. A label denotes a physical particle,
so translates of one cell representative can have different labels.
No Boolean reduction is performed on the smooth readouts.
-/

namespace PairLab.Degree
open MvPolynomial
open scoped Classical
noncomputable section

abbrev Poly (I : Type*) := MvPolynomial I ℝ

variable {I U J B : Type*}

/-! ## Substitution of readouts and correlation polynomials -/

theorem scale_le (w : ℝ) (p : Poly I) :
    (C w * p).totalDegree ≤ p.totalDegree := by
  simpa only [totalDegree_C, zero_add] using totalDegree_mul (C w) p

def readout (s : Finset I) (w : I → ℝ) : Poly I := ∑ i ∈ s, C (w i) * X i

theorem readout_le (s : Finset I) (w : I → ℝ) : (readout s w).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (scale_le (w i) (X i)).trans (totalDegree_X i).le

def substReads (u : U → Poly I) (p : Poly U) : Poly I := p.eval₂ C u

theorem eval_subst (u : U → Poly I) (p : Poly U) (x : I → ℝ) :
    eval x (substReads u p) = eval (fun i => eval x (u i)) p := by
  rw [substReads, eval₂_eq, eval_eq (fun i => eval x (u i)) p]
  simp only [map_sum, map_mul, eval_C, map_prod, map_pow]

/-- Replacing each formal input by a polynomial of degree at most k
multiplies the total-degree bound by k. -/
theorem subst_le (u : U → Poly I) (p : Poly U) (k : ℕ)
    (hu : ∀ i, (u i).totalDegree ≤ k) :
    (substReads u p).totalDegree ≤ p.totalDegree * k := by
  rw [substReads, eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  refine (scale_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ d.support, d i * k :=
      Finset.sum_le_sum fun i _ => (totalDegree_pow (u i) (d i)).trans
        (Nat.mul_le_mul_left _ (hu i))
    _ = (d.sum fun _ n => n) * k := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right k (le_totalDegree hd)

theorem subst_readouts_le (s : Finset I) (w : U → I → ℝ) (p : Poly U) :
    (substReads (fun i => readout s (w i)) p).totalDegree ≤ p.totalDegree := by
  simpa only [mul_one] using subst_le (fun i => readout s (w i)) p 1
    (fun i => readout_le s (w i))

/-- A finite k-point correlation with arbitrary weights and repeated positions. -/
def corr {k : ℕ} (Z : Finset J) (w : J → ℝ) (pos : J → Fin k → I) : Poly I :=
  ∑ z ∈ Z, C (w z) * ∏ i, X (pos z i)

theorem corr_le {k : ℕ} (Z : Finset J) (w : J → ℝ) (pos : J → Fin k → I) :
    (corr Z w pos).totalDegree ≤ k := by
  apply totalDegree_finsetSum_le
  intro z _
  refine (scale_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  simp

theorem triple_seed (Z : Finset J) (w : J → ℝ) (u v : J → Fin 3 → I) :
    (corr Z w u + corr Z w v).totalDegree ≤ 3 :=
  (totalDegree_add _ _).trans (max_le (corr_le ..) (corr_le ..))

theorem pair_seed (Z : Finset J) (w : J → ℝ) (u v : J → Fin 2 → I) :
    (corr Z w u * corr Z w v).totalDegree ≤ 4 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (corr_le ..) (corr_le ..))

/-! ## From monomials to unordered sets of distinct particles -/

def available (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

theorem eval_readout (S s : Finset I) (w : I → ℝ) :
    eval (available S) (readout s w) = ∑ i ∈ s with i ∈ S, w i := by
  simp only [readout, map_sum, map_mul, eval_C, eval_X, available, Finset.sum_filter,
    mul_ite, mul_one, mul_zero]

def framed (F : Finset I) (p : Poly I) (S : Finset I) : ℝ :=
  if F ⊆ S then eval (available S) p else 0

/-- One coefficient per unordered cluster, independent of the ambient
choice of occupied particles S. -/
def BodyLE (k : ℕ) (E : Finset I → ℝ) : Prop :=
  ∃ w : Finset I → ℝ, ∀ S, E S = ∑ T ∈ S.powerset with T.card ≤ k, w T

theorem monomial_card (F : Finset I) (p : Poly I) {d : I →₀ ℕ} (hd : d ∈ p.support) :
    (F ∪ d.support).card ≤ F.card + p.totalDegree := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  calc
    _ = ∑ _i ∈ d.support, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ d.support, d i :=
      Finset.sum_le_sum fun _ hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ _ := le_totalDegree hd

private theorem indicator_prod (S : Finset I) (d : I →₀ ℕ) :
    (∏ i ∈ d.support, available S i ^ d i) = if d.support ⊆ S then 1 else 0 := by
  split
  next h => exact Finset.prod_eq_one fun i hi => by simp [available, h hi]
  next h =>
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (by simp [available, hn, zero_pow (Finsupp.mem_support_iff.mp hi)])

theorem framed_eq (F : Finset I) (p : Poly I) (S : Finset I) :
    framed F p S = ∑ d ∈ p.support, if F ∪ d.support ⊆ S then p.coeff d else 0 := by
  by_cases h : F ⊆ S
  · simp only [framed, ite_true, eval_eq, indicator_prod, Finset.union_subset_iff,
      h, true_and, mul_ite, mul_one, mul_zero]
  · simp [framed, h, Finset.union_subset_iff]

/-- Group by the union of the frame and the actual support of each monomial.
This absorbs all ordering multiplicities and coincident particle assignments. -/
theorem degree_to_body (F : Finset I) (p : Poly I) {k : ℕ}
    (hk : F.card + p.totalDegree ≤ k) : BodyLE k (framed F p) := by
  refine ⟨fun T => ∑ d ∈ p.support with F ∪ d.support = T, p.coeff d, ?_⟩
  intro S
  rw [framed_eq, Finset.sum_fiberwise_eq_sum_filter p.support _
    (fun d => F ∪ d.support) (fun d => p.coeff d), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_powerset, (monomial_card F p hd).trans hk, and_true]

theorem body_sum {k : ℕ} (s : Finset J) (E : J → Finset I → ℝ)
    (h : ∀ j, BodyLE k (E j)) : BodyLE k (fun S => ∑ j ∈ s, E j S) := by
  unfold BodyLE at *
  choose w hw using h
  refine ⟨fun T => ∑ j ∈ s, w j T, ?_⟩
  intro S
  simp only [hw]
  rw [Finset.sum_comm]

/-! ## Orientation words and the frozen factor -/

def seedCost (h : ℕ) := if h = 2 then 3 else 4
def frozenCost (h : ℕ) := if h = 2 then 3 else 0
def orientCost (h r : ℕ) := seedCost h + 2 * (r - 1)
def selectorCost (h : ℕ) := min (8 * h) 48

/-- A finite linear combination of the words used in the rank filtration.
Indices in a word may repeat. The seed occurs precisely once per row. -/
structure Orientation (I J B : Type*) where
  rows : Finset B
  coeff : B → ℝ
  seed : B → Poly I
  word : B → List J
  pair : J → Poly I
  base : J → ℝ
  ball : Finset J

namespace Orientation
variable (o : Orientation I J B)

def Valid (h r : ℕ) : Prop :=
  (∀ j, (o.pair j).totalDegree ≤ 2) ∧
  (∀ b ∈ o.rows, (o.seed b).totalDegree ≤ seedCost h) ∧
  (∀ b ∈ o.rows, (o.word b).length ≤ r - 1)

def poly (c : J → Poly I) : Poly I :=
  ∑ b ∈ o.rows, C (o.coeff b) * (o.seed b * ((o.word b).map c).prod)

def frozen (h : ℕ) : Poly I :=
  if h = 2 then o.poly (fun j => C (o.base j)) else 1

private theorem list_bound (c : J → Poly I) (d : ℕ) (hc : ∀ j, (c j).totalDegree ≤ d)
    (l : List J) : (l.map c).prod.totalDegree ≤ d * l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hc j) ih)

theorem poly_le {h r : ℕ} (ho : o.Valid h r) (c : J → Poly I)
    (d : ℕ) (hc : ∀ j, (c j).totalDegree ≤ d) :
    (o.poly c).totalDegree ≤ seedCost h + d * (r - 1) := by
  apply totalDegree_finsetSum_le
  intro b hb
  refine (scale_le _ _).trans ((totalDegree_mul _ _).trans (Nat.add_le_add (ho.2.1 b hb) ?_))
  exact (list_bound c d hc _).trans (Nat.mul_le_mul_left _ (ho.2.2 b hb))

theorem orient_le {h r : ℕ} (ho : o.Valid h r) :
    (o.poly o.pair).totalDegree ≤ orientCost h r := o.poly_le ho _ 2 ho.1

/-- Freezing the pairs never duplicates the triple seed. -/
theorem frozen_le {h r : ℕ} (ho : o.Valid h r) :
    (o.frozen h).totalDegree ≤ frozenCost h := by
  by_cases hh : h = 2
  · simpa [frozen, frozenCost, seedCost, hh] using
      o.poly_le ho (fun j => C (o.base j)) 0 (fun _ => (totalDegree_C _).le)
  · simp [frozen, frozenCost, hh]

theorem frozen_agrees (v : I → ℝ) (hc : ∀ j, eval v (o.pair j) = o.base j) :
    eval v (o.frozen 2) = eval v (o.poly o.pair) := by
  simp only [frozen, ite_true, poly, map_sum, map_mul, eval_C, map_list_prod, List.map_map,
    Function.comp_def, hc]

def normGap : Poly I :=
  (∑ j ∈ o.ball, o.pair j ^ 2) + C (-(∑ j ∈ o.ball, o.base j ^ 2))

def innerGap : Poly I :=
  C (∑ j ∈ o.ball, o.base j ^ 2) + ∑ j ∈ o.ball, C (-o.base j) * o.pair j

theorem norm_le {h r : ℕ} (ho : o.Valid h r) : o.normGap.totalDegree ≤ 4 := by
  refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le ?_)
    (by rw [totalDegree_C]; exact Nat.zero_le _))
  intro j _
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (ho.1 j))

theorem inner_le {h r : ℕ} (ho : o.Valid h r) : o.innerGap.totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le _)
    (totalDegree_finsetSum_le ?_))
  exact fun j _ => (scale_le _ _).trans (ho.1 j)

end Orientation

/-! ## Frame terms and the local penalties -/

private theorem add_le {p q : Poly I} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ n := (totalDegree_add _ _).trans (max_le hp hq)

theorem product_selector_le (s : Finset J) (pen : J → Poly I)
    (hp : ∀ j ∈ s, (pen j).totalDegree ≤ 8) :
    (∏ j ∈ s, pen j).totalDegree ≤ 8 * s.card := by
  calc
    _ ≤ ∑ j ∈ s, (pen j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _j ∈ s, (8 : ℕ) := Finset.sum_le_sum hp
    _ = _ := by simp [Nat.mul_comm]

/-- Root, particle count and periodicity penalties are squares of affine
readouts. Extra forbidden sites enter linearly. All are added to p. -/
def localPenalty (p : Poly I) (s : Finset J) (errors : J → Poly I) (extra : Poly I) :=
  p + (∑ j ∈ s, errors j ^ 2) + extra

theorem localPenalty_le {p : Poly I} (s : Finset J) (errors : J → Poly I) (extra : Poly I)
    {h : ℕ} (hh : 0 < h) (hp : p.totalDegree ≤ selectorCost h)
    (he : ∀ j, (errors j).totalDegree ≤ 1) (hx : extra.totalDegree ≤ 1) :
    (localPenalty p s errors extra).totalDegree ≤ selectorCost h := by
  have hm : 2 ≤ selectorCost h := by unfold selectorCost; omega
  refine add_le (add_le hp (totalDegree_finsetSum_le ?_)) (hx.trans (by omega))
  exact fun j _ => (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left 2 (he j)).trans hm)

theorem geometry_le (s : Finset I) (w : I → ℝ) (fixed : ℝ) :
    (C fixed + readout s w).totalDegree ≤ 1 := add_le (by simp) (readout_le ..)

structure Weights where
  gate : ℝ
  geometry : ℝ
  sphere : ℝ
  alignment : ℝ
  penalty : ℝ
  reward : ℝ

/-- Coefficients depend on the fixed frame. The norm penalty contains only
pair readings, and the selector is multiplied by A times its frozen factor. -/
def frame (o : Orientation I J B) (h : ℕ) (w : Weights) (G P : Poly I) : Poly I :=
  let A := o.poly o.pair
  C w.gate * (C w.geometry * G +
    C w.sphere * (o.normGap ^ 2) +
    C w.alignment * (A ^ 2 * o.innerGap) +
    C w.penalty * (A * o.frozen h * P) +
    C (-w.reward) * A ^ 2)

def degreeLimit (h r : ℕ) :=
  max 8 (max (2 * orientCost h r + 2) (orientCost h r + frozenCost h + selectorCost h))

theorem frame_degree (o : Orientation I J B) {h r : ℕ} (ho : o.Valid h r)
    (w : Weights) (G P : Poly I) (hg : G.totalDegree ≤ 1)
    (hp : P.totalDegree ≤ selectorCost h) :
    (frame o h w G P).totalDegree ≤ degreeLimit h r := by
  have h8 : 8 ≤ degreeLimit h r := le_max_left _ _
  have h2 : 2 * orientCost h r + 2 ≤ degreeLimit h r :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hP : orientCost h r + frozenCost h + selectorCost h ≤ degreeLimit h r :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsq := (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (o.orient_le ho))
  unfold frame
  refine (scale_le _ _).trans (add_le (add_le (add_le (add_le ?_ ?_) ?_) ?_) ?_)
  · exact (scale_le _ _).trans (hg.trans (by omega))
  · exact (scale_le _ _).trans ((totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left 2 (o.norm_le ho)).trans h8))
  · exact (scale_le _ _).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add hsq (o.inner_le ho)).trans h2))
  · refine (scale_le _ _).trans ((totalDegree_mul _ _).trans ((Nat.add_le_add ?_ hp).trans hP))
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (o.orient_le ho) (o.frozen_le ho))
  · exact (scale_le _ _).trans (hsq.trans (by omega))

/-! ## Arithmetic of the three branches and the crowding penalty -/

def branchLimit (h : ℕ) := if h = 2 then 105 else if h = 4 then 63 else 71

theorem branch_limit {h r : ℕ} (hh : 0 < h) (he : Even h) (hi : r * h ≤ 48) :
    5 + degreeLimit h r ≤ branchLimit h := by
  obtain ⟨m, hm⟩ := he
  by_cases h2 : h = 2
  · subst h2
    simp only [degreeLimit, branchLimit, orientCost, seedCost, frozenCost, selectorCost,
      ite_true]
    omega
  by_cases h4 : h = 4
  · subst h4
    simp only [degreeLimit, branchLimit, orientCost, seedCost, frozenCost, selectorCost,
      ite_eq_right h2, ite_true]
    omega
  have h6 : 6 ≤ h := by omega
  have hr : r * 6 ≤ 48 := (Nat.mul_le_mul_left r h6).trans hi
  simp only [degreeLimit, branchLimit, orientCost, seedCost, frozenCost, selectorCost,
    ite_eq_right h2, ite_eq_right h4]
  omega

theorem index_limit {h D : ℕ} (hh : 0 < h) (he : Even h) (hi : D ≤ 48) :
    5 + degreeLimit h (D / h) ≤ 105 := by
  refine (branch_limit hh he ((Nat.div_mul_le_self D h).trans hi)).trans ?_
  unfold branchLimit
  split_ifs <;> decide

/-- The five ordered frame vertices are included even when no readout
uses them. Each input is replaced by a weighted sum over particle labels.
The interpolation, selector and index bounds are explicit inputs. -/
theorem optimized_frame_body {h D : ℕ} (hh : 0 < h) (he : Even h) (hi : D ≤ 48)
    (o : Orientation U J B) (ho : o.Valid h (D / h)) (w : Weights)
    (G P : Poly U) (hg : G.totalDegree ≤ 1) (hp : P.totalDegree ≤ selectorCost h)
    (F : Finset I) (hF : F.card = 5) (s : Finset I) (φ : U → I → ℝ) :
    BodyLE 105 (framed F (substReads (fun v => readout s (φ v)) (frame o h w G P))) := by
  apply degree_to_body
  rw [hF]
  have hd := (subst_readouts_le s φ _).trans (frame_degree o ho w G P hg hp)
  exact (Nat.add_le_add_left hd 5).trans (index_limit hh he hi)

/-- With one distinguished particle and a powersum of its neighbours,
the required order is at most one plus the exponent. -/
theorem crowding_body (i : I) (s : Finset I) (θ : I → ℝ) (a : ℕ) :
    BodyLE (1 + a) (framed {i} (readout (s.erase i) θ ^ a)) := by
  apply degree_to_body
  rw [Finset.card_singleton]
  apply Nat.add_le_add_left
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left a (readout_le _ _)).trans
    (Nat.mul_one a).le)

theorem optimized_crowding_body (i : I) (s : Finset I) (θ : I → ℝ) :
    BodyLE 105 (framed {i} (readout (s.erase i) θ ^ 104)) :=
  crowding_body i s θ 104

/-! ## Finite assembly after removing the per-particle constant -/

structure FrameData (I U J B : Type*) (h D : ℕ) where
  vertices : Finset I
  five : vertices.card = 5
  vicinity : Finset I
  windows : U → I → ℝ
  coeff : Weights
  orientation : Orientation U J B
  words : orientation.Valid h (D / h)
  G : Poly U
  P : Poly U
  geometry : G.totalDegree ≤ 1
  selector : P.totalDegree ≤ selectorCost h

variable {h D : ℕ}

def FrameData.value (f : FrameData I U J B h D) (S : Finset I) : ℝ :=
  if f.vertices ⊆ S then
    eval (fun v => ∑ i ∈ f.vicinity with i ∈ S, f.windows v i)
      (frame f.orientation h f.coeff f.G f.P)
  else 0

theorem FrameData.body (f : FrameData I U J B h D)
    (hh : 0 < h) (he : Even h) (hi : D ≤ 48) : BodyLE 105 f.value := by
  obtain ⟨w, hw⟩ := optimized_frame_body hh he hi f.orientation f.words f.coeff f.G f.P f.geometry
      f.selector f.vertices f.five f.vicinity f.windows
  exact ⟨w, fun S => by simpa only [FrameData.value, framed, eval_subst, eval_readout] using hw S⟩

def crowd (i : I) (s : Finset I) (θ : I → ℝ) (S : Finset I) : ℝ :=
  if i ∈ S then (∑ j ∈ s.erase i with j ∈ S, θ j) ^ 104 else 0

theorem crowd_le (i : I) (s : Finset I) (θ : I → ℝ) :
    BodyLE 105 (crowd i s θ) := by
  obtain ⟨w, hw⟩ := optimized_crowding_body i s θ
  refine ⟨w, fun S => ?_⟩
  simpa only [crowd, framed, Finset.singleton_subset_iff, map_pow, eval_readout] using hw S

theorem body_add_scaled {k : ℕ} {E G : Finset I → ℝ} (he : BodyLE k E)
    (hg : BodyLE k G) (c : ℝ) : BodyLE k (fun S => E S + c * G S) := by
  obtain ⟨w, hw⟩ := he
  obtain ⟨v, hv⟩ := hg
  refine ⟨fun T => w T + c * v T, fun S => ?_⟩
  simp only [hw, hv, Finset.sum_add_distrib, Finset.mul_sum]

private theorem omit_small {E : Finset I → ℝ} (he : BodyLE 105 E)
    (hz : ∀ S : Finset I, S.card < 2 → E S = 0) :
    ∃ w : Finset I → ℝ, ∀ S, E S = ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, w T := by
  obtain ⟨w, hw⟩ := he
  have h0 : w ∅ = 0 := by
    simpa [Finset.filter_singleton] using (hw ∅).symm.trans (hz ∅ (by simp))
  have ht (T : Finset I) (hT : T.card < 2) : w T = 0 := by
    have eq := (hw T).symm.trans (hz T hT)
    rw [Finset.sum_eq_single T] at eq
    · exact eq
    · intro t ht hne
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      rw [Finset.card_eq_zero.mp (by omega : t.card = 0)]
      exact h0
    · simp [show T.card ≤ 105 by omega]
  refine ⟨w, fun S => ?_⟩
  rw [hw]
  symm
  apply Finset.sum_subset
  · intro T hT
    obtain ⟨hm, _, hk⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hm, hk⟩
  · intro T hT hn
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hT
    exact ht T (lt_of_not_ge fun hl => hn (Finset.mem_filter.mpr ⟨hm, hl, hk⟩))

/-- A single coefficient table works for every finite subset of the particle
labels. The frame and neighbourhood data are fixed while this subset varies.
This assertion concerns order, not existence of the geometric selectors. -/
theorem two_to_105 {A : Type*} (hh : 0 < h) (he : Even h) (hi : D ≤ 48)
    (frames : Finset A) (f : A → FrameData I U J B h D)
    (roots : Finset I) (neighbours : I → Finset I) (θ : I → I → ℝ) (c : ℝ) :
    ∃ w : Finset I → ℝ, ∀ S : Finset I,
      (∑ a ∈ frames, (f a).value S) + c * (∑ i ∈ roots, crowd i (neighbours i) (θ i) S) =
        ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, w T := by
  apply omit_small
  · exact body_add_scaled (body_sum frames _ (fun a => (f a).body hh he hi))
      (body_sum roots _ (fun i => crowd_le i (neighbours i) (θ i))) c
  intro S hS
  have hf (a : A) : (f a).value S = 0 := by
    have hn : ¬ (f a).vertices ⊆ S := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [(f a).five] at this
      omega
    exact ite_eq_right hn
  have hc (i : I) : crowd i (neighbours i) (θ i) S = 0 := by
    unfold crowd
    split
    next hit =>
      have hempty : ((neighbours i).erase i).filter (· ∈ S) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨hm, hjS⟩ := Finset.mem_filter.mp hj
        exact (Finset.mem_erase.mp hm).1 (Finset.card_le_one_iff.mp
          (show S.card ≤ 1 by omega) hjS hit)
      rw [hempty, Finset.sum_empty, zero_pow (by decide : 104 ≠ 0)]
    next => rfl
  simp [hf, hc]

end
end PairLab.Degree
