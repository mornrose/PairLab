module
public import PairLab.Degree
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Lexicographic penalties for the reduced-degree energy. The first three
coefficients are picked on a finite Boolean table. The last one is uniform
on a compact set of continuous readouts. -/
namespace PairLab.Penalty
open MvPolynomial Degree
open scoped Classical
noncomputable section

theorem dominate {X : Type*} (S : Finset X) (cost residual : X → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, 0 < cost x → 0 < c * cost x + residual x := by
  let w (x : X) := |(-residual x) / cost x|
  refine ⟨(∑ x ∈ S, w x) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos, ?_⟩
  intro x hx hpos
  have h : (-residual x) / cost x < (∑ y ∈ S, w y) + 1 :=
    lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (f := w) (fun _ _ => abs_nonneg _) hx))
      (lt_add_one _)
  linarith only [(div_lt_iff₀ hpos).mp h]

structure Signals (I : Type*) where
  A : Poly I
  F : Poly I
  P : Poly I
  N : Poly I
  J : Poly I

variable {I : Type*}

def fromOrientation {J B : Type*} (o : Degree.Orientation I J B) (h : ℕ)
    (P : Poly I) : Signals I :=
  ⟨o.poly o.pair, o.frozen h, P, o.normGap, o.innerGap⟩

theorem sphere_identity {J B : Type*} (o : Degree.Orientation I J B) (v : I → ℝ) :
    eval v o.normGap + 2 * eval v o.innerGap =
      ∑ j ∈ o.ball, (eval v (o.pair j) - o.base j)^2 := by
  simp only [Degree.Orientation.normGap, Degree.Orientation.innerGap, map_sum, map_add,
    map_mul, map_pow, eval_C]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have eq : (∑ j ∈ o.ball, 2 * eval v (o.pair j) * o.base j) =
      -2 * ∑ j ∈ o.ball, -o.base j * eval v (o.pair j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [eq]
  ring

theorem sphere_sep {J B : Type*} (o : Degree.Orientation I J B) (v : I → ℝ)
    (hn : eval v o.normGap = 0) :
    0 ≤ eval v o.innerGap ∧
    (eval v o.innerGap = 0 → ∀ j ∈ o.ball, eval v (o.pair j) = o.base j) := by
  have hid := sphere_identity o v
  have hnn : 0 ≤ ∑ j ∈ o.ball, (eval v (o.pair j) - o.base j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith only [hn, hid, hnn], ?_⟩
  intro he j hj
  have hle := Finset.single_le_sum (f := fun j => (eval v (o.pair j) - o.base j)^2)
    (fun _ _ => sq_nonneg _) hj
  nlinarith only [hn, he, hid, hle, sq_nonneg (eval v (o.pair j) - o.base j)]

namespace Signals
variable (s : Signals I)

def last (d c : ℝ) (v : I → ℝ) : ℝ :=
  c * (eval v s.A * eval v s.F * eval v s.P) + -d * (eval v s.A)^2

def aligned (d c l : ℝ) (v : I → ℝ) : ℝ :=
  l * ((eval v s.A)^2 * eval v s.J) + s.last d c v

def rest (d c l b : ℝ) (v : I → ℝ) : ℝ :=
  b * (eval v s.N)^2 + s.aligned d c l v

def accepts (v : I → ℝ) : Prop :=
  eval v s.N = 0 ∧ eval v s.J = 0 ∧ eval v s.P = 0

def Compatible (v : I → ℝ) : Prop :=
  0 ≤ eval v s.P ∧ (eval v s.N = 0 → 0 ≤ eval v s.J) ∧
  (eval v s.N = 0 → eval v s.J = 0 → eval v s.F = eval v s.A)

theorem finite_layers (S : Finset (I → ℝ)) (d : ℝ) (ok : ∀ v ∈ S, s.Compatible v) :
    ∃ c l b : ℝ, 0 < c ∧ 0 < l ∧ 0 < b ∧
      ∀ v ∈ S, ¬ s.accepts v →
      (0 < s.rest d c l b v ∨ (eval v s.A = 0 ∧ s.rest d c l b v = 0)) := by
  obtain ⟨c,hc,hc'⟩ := dominate S (fun v => eval v s.P) (fun _ => -d)
  obtain ⟨l,hl,hl'⟩ := dominate S (fun v => (eval v s.A)^2 * eval v s.J) (s.last d c)
  obtain ⟨b,hb,hb'⟩ := dominate S (fun v => (eval v s.N)^2) (s.aligned d c l)
  refine ⟨c,l,b,hc,hl,hb,?_⟩
  intro v hv hbad
  by_cases hn : eval v s.N = 0
  · by_cases ha : eval v s.A = 0
    · exact Or.inr ⟨ha, by simp [rest, aligned, last, ha, hn]⟩
    left
    have ha2 := sq_pos_of_ne_zero ha
    obtain ⟨hp,hj,hf⟩ := ok v hv
    simp only [rest, hn, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    rcases (hj hn).eq_or_lt with hj0 | hjpos
    · have hpos := hp.lt_of_ne fun e => hbad ⟨hn,hj0.symm,e.symm⟩
      have h := mul_pos ha2 (hc' v hv hpos)
      simp only [aligned, last, hj0.symm, hf hn hj0.symm, mul_zero, zero_add]
      linarith only [h]
    · exact hl' v hv (mul_pos ha2 hjpos)
  · exact Or.inl (hb' v hv (sq_pos_of_ne_zero hn))

theorem continuous_rest (d c l b : ℝ) : Continuous (s.rest d c l b) := by
  unfold rest aligned last
  have he : ∀ p : Poly I, Continuous fun v => eval v p := MvPolynomial.continuous_eval
  exact (continuous_const.mul ((he s.N).pow 2)).add
    ((continuous_const.mul (((he s.A).pow 2).mul (he s.J))).add
      ((continuous_const.mul (((he s.A).mul (he s.F)).mul (he s.P))).add
        (continuous_const.mul ((he s.A).pow 2))))

/-- No assumption that all readouts are Boolean globally. A sufficiently
large geometry coefficient controls the region g ≥ ε by compactness. -/
theorem choose_weights (S : Finset (I → ℝ)) (K : Set (I → ℝ)) (hK : IsCompact K)
    (d ε : ℝ) (hε : 0 < ε) (ok : ∀ v ∈ S, s.Compatible v) :
    ∃ c l b M : ℝ, 0 < c ∧ 0 < l ∧ 0 < b ∧ 0 < M ∧
      ∀ v ∈ K, ∀ g : ℝ, 0 ≤ g → (g < ε → v ∈ S) →
      (g < ε → s.accepts v → eval v s.A = 1) →
      ((g < ε ∧ s.accepts v ∧ M*g + s.rest d c l b v = M*g - d) ∨
       0 < M*g + s.rest d c l b v ∨
       (eval v s.A = 0 ∧ g = 0 ∧ M*g + s.rest d c l b v = 0)) := by
  obtain ⟨c,l,b,hc,hl,hb,f⟩ := s.finite_layers S d ok
  obtain ⟨m,hm⟩ := hK.bddBelow_image (s.continuous_rest d c l b).continuousOn
  let M := (|m| + 1) / ε
  have hM : 0 < M := by unfold M; positivity
  refine ⟨c,l,b,M,hc,hl,hb,hM,?_⟩
  intro v hv g hg hfin hacc
  by_cases h : g < ε
  · by_cases a : s.accepts v
    · left
      refine ⟨h,a,?_⟩
      simp only [rest,aligned,last,a.1,a.2.1,a.2.2,hacc h a]
      ring
    right
    rcases f v (hfin h) a with hpos | ⟨hA,hzero⟩
    · exact Or.inl (add_pos_of_nonneg_of_pos (mul_nonneg hM.le hg) hpos)
    · rcases hg.eq_or_lt with he | he
      · exact Or.inr ⟨hA,he.symm,by rw [hzero,← he,mul_zero,add_zero]⟩
      · exact Or.inl (by rw [hzero, add_zero]; exact mul_pos hM he)
  · right; left
    have hlb : m ≤ s.rest d c l b v := hm ⟨v,hv,rfl⟩
    have hm' : M * ε = |m| + 1 := div_mul_cancel₀ _ hε.ne'
    linarith only [neg_le_abs m, hlb, hm', mul_le_mul_of_nonneg_left (le_of_not_gt h) hM.le]

end Signals

variable {J B : Type*} (o : Degree.Orientation I J B) (h : ℕ) (P : Poly I)

theorem freeze_local (covered : ∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball) (v : I → ℝ)
    (eq : ∀ j ∈ o.ball, eval v (o.pair j) = o.base j) :
    eval v (o.frozen 2) = eval v (o.poly o.pair) := by
  simp only [Degree.Orientation.frozen, ite_true, Degree.Orientation.poly, map_sum, map_mul,
    eval_C, map_list_prod, List.map_map, Function.comp_def]
  apply Finset.sum_congr rfl
  intro b hb
  have e : (o.word b).map (fun j => o.base j) =
      (o.word b).map (fun j => eval v (o.pair j)) :=
    List.map_congr_left fun j hj => (eq j (covered b hb j hj)).symm
  rw [e]

theorem compatible (covered : ∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball) (v : I → ℝ) (hP : 0 ≤ eval v P)
    (start : h ≠ 2 → (∀ j ∈ o.ball, eval v (o.pair j) = o.base j) → eval v (o.poly o.pair) = 1) :
    (fromOrientation o h P).Compatible v := by
  refine ⟨hP, fun hn => (sphere_sep o v hn).1, fun hn hj => ?_⟩
  have hf := freeze_local o covered v ((sphere_sep o v hn).2 hj)
  change eval v (o.frozen h) = eval v (o.poly o.pair)
  by_cases hh : h = 2
  · rw [hh]; exact hf
  · rw [start hh ((sphere_sep o v hn).2 hj)]
    simp [Degree.Orientation.frozen, hh]

theorem frame_eval (d c l b M a : ℝ) (G : Poly I) (v : I → ℝ) :
    eval v (Degree.frame o h ⟨a,M,b,l,c,d⟩ G P) =
      a * (M * eval v G + (fromOrientation o h P).rest d c l b v) := by
  simp only [Degree.frame, Signals.rest, Signals.aligned, Signals.last, fromOrientation, map_mul,
    map_add, eval_C, map_pow]
  ring

/-- One set of positive coefficients works simultaneously for all gate values,
all geometry polynomials and all inputs in the compact window range. -/
theorem uniform_frame (S : Finset (I → ℝ)) (K : Set (I → ℝ)) (hK : IsCompact K)
    (covered : ∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball) (hp : ∀ v ∈ S, 0 ≤ eval v P)
    (seed : ∀ v ∈ S, h ≠ 2 → (∀ j ∈ o.ball, eval v (o.pair j) = o.base j) → eval v (o.poly o.pair) = 1)
    (d ε : ℝ) (hε : 0 < ε) :
    ∃ c l b M : ℝ, 0 < c ∧ 0 < l ∧ 0 < b ∧ 0 < M ∧
    ∀ (v : I → ℝ), v ∈ K → ∀ G : Poly I, 0 ≤ eval v G →
      (eval v G < ε → v ∈ S) →
      (eval v G < ε → (fromOrientation o h P).accepts v → eval v (o.poly o.pair) = 1) →
      ∀ a : ℝ, 0 < a →
      let price := eval v (Degree.frame o h ⟨a,M,b,l,c,d⟩ G P)
      (eval v G < ε ∧ (fromOrientation o h P).accepts v ∧ price = a * (M * eval v G - d)) ∨
      0 < price ∨ (eval v (o.poly o.pair) = 0 ∧ eval v G = 0 ∧ price = 0) := by
  have ok := fun v hv => compatible o h P covered v (hp v hv) (seed v hv)
  obtain ⟨c,l,b,M,hc,hl,hb,hM,hw⟩ :=
    (fromOrientation o h P).choose_weights S K hK d ε hε ok
  refine ⟨c,l,b,M,hc,hl,hb,hM,?_⟩
  intro v hv G hg hfin ha a hpos
  dsimp only
  rw [frame_eval]
  rcases hw v hv _ hg hfin ha with ⟨h₁,h₂,h₃⟩ | h₁ | ⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₁,h₂, congrArg (fun z => a*z) h₃⟩
  · exact Or.inr (Or.inl (mul_pos hpos h₁))
  · exact Or.inr (Or.inr ⟨h₁,h₂,by rw [h₃, mul_zero]⟩)

end
end PairLab.Penalty

