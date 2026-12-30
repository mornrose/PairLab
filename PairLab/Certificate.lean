module
public import PairLab.Penalty
public import PairLab.Ledger

@[expose] public section

/-! A uniform set of frame coefficients chosen before the competitor.
The geometric inputs concern its measured readouts and incidences. No sign
of an individual frame cost is assumed. -/
namespace PairLab.Certificate
open MvPolynomial Degree Penalty
open scoped Classical
noncomputable section

structure Scheme (I J B : Type) where
  o : Degree.Orientation I J B
  h : ℕ
  P : Poly I
  S : Finset (I → ℝ)
  K : Set (I → ℝ)
  compact : IsCompact K
  covered : ∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball
  nonneg : ∀ v ∈ S, 0 ≤ eval v P
  seed : ∀ v ∈ S, h ≠ 2 → (∀ j ∈ o.ball, eval v (o.pair j) = o.base j) → eval v (o.poly o.pair) = 1
  m : ℕ
  g : ℕ
  m_pos : 0 < m
  g_pos : 0 < g
  ε : ℝ
  ε_pos : 0 < ε

variable {I J B : Type} (s : Scheme I J B)

def reward : ℝ := (s.m : ℝ) / s.g

def A (v : I → ℝ) := eval v (s.o.poly s.o.pair)
def accepts (v : I → ℝ) := (fromOrientation s.o s.h s.P).accepts v

structure Coeff where
  c : ℝ
  l : ℝ
  b : ℝ
  M : ℝ

def price (w : Coeff) (a : ℝ) (G : Poly I) (v : I → ℝ) :=
  eval v (Degree.frame s.o s.h ⟨a,w.M,w.b,w.l,w.c,reward s⟩ G s.P)

structure Calibrated (w : Coeff) : Prop where
  positive : 0 < w.c ∧ 0 < w.l ∧ 0 < w.b ∧ 0 < w.M
  classify : ∀ v ∈ s.K, ∀ G : Poly I, 0 ≤ eval v G →
    (eval v G < s.ε → v ∈ s.S) → (eval v G < s.ε → accepts s v → A s v = 1) →
    ∀ a : ℝ, 0 < a →
    (eval v G < s.ε ∧ accepts s v ∧ price s w a G v = a * (w.M * eval v G - reward s)) ∨
     0 < price s w a G v ∨ (A s v = 0 ∧ eval v G = 0 ∧ price s w a G v = 0)

theorem calibrate : ∃ w, Calibrated s w := by
  obtain ⟨c,l,b,M,hc,hl,hb,hM,hu⟩ := uniform_frame s.o s.h s.P s.S s.K s.compact
    s.covered s.nonneg s.seed (reward s) s.ε s.ε_pos
  exact ⟨⟨c,l,b,M⟩,⟨hc,hl,hb,hM⟩,hu⟩

structure Observations (F U : Type) where
  gate : F → ℝ
  G : F → Poly I
  v : F → (I → ℝ)
  slots : F → List U
  bounded : ∀ f, v f ∈ s.K
  range : ∀ f, 0 < gate f ∧ gate f ≤ 1
  geo : ∀ f, 0 ≤ eval (v f) (G f)
  discrete : ∀ f, eval (v f) (G f) < s.ε → v f ∈ s.S
  retained : ∀ f, eval (v f) (G f) < s.ε → accepts s (v f) → A s (v f) = 1
  enough : ∀ f, eval (v f) (G f) < s.ε → accepts s (v f) → s.m ≤ (slots f).length

variable {F U : Type} (O : Observations s F U)

def valid (f : F) := eval (O.v f) (O.G f) < s.ε ∧ accepts s (O.v f)

def localCell (w : Coeff) : Ledger.Cell F U where
  m := s.m
  g := s.g
  B := w.M
  active f := A s (O.v f) ≠ 0
  good := valid s O
  gate := O.gate
  geometry f := eval (O.v f) (O.G f)
  cost f := price s w (O.gate f) (O.G f) (O.v f)
  slots := O.slots

theorem valid_cost (w : Coeff) (f : F) (hg : valid s O f) :
    (localCell s O w).cost f = O.gate f * (w.M * eval (O.v f) (O.G f) - reward s) := by
  change price s w _ _ _ = _
  unfold price
  rw [frame_eval]
  have ha : eval (O.v f) (fromOrientation s.o s.h s.P).A = 1 :=
    O.retained f hg.1 hg.2
  simp only [Signals.rest, Signals.aligned, Signals.last, ha, hg.2.1, hg.2.2.1, hg.2.2.2]
  ring

variable [Fintype F] [Fintype U] [DecidableEq U]

def capacity : Prop :=
  ∀ u : U, (∑ f, (if valid s O f then O.slots f else []).count u) ≤ s.g

omit [Fintype U] in
theorem local_tests {w : Coeff} (hw : Calibrated s w) (cap : capacity s O) :
    (localCell s O w).Local := by
  have bad (f : F) (h : ¬ valid s O f) : 0 < (localCell s O w).cost f ∨
      (A s (O.v f) = 0 ∧ (localCell s O w).cost f = 0) := by
    rcases hw.classify _ (O.bounded f) _ (O.geo f) (O.discrete f) (O.retained f)
      (O.gate f) (O.range f).1 with ⟨h₁,h₂,_⟩ | h₁ | ⟨h₁,_,h₂⟩
    · exact (h ⟨h₁,h₂⟩).elim
    · exact Or.inl h₁
    · exact Or.inr ⟨h₁,h₂⟩
  refine ⟨s.m_pos, s.g_pos, hw.positive.2.2.2, ?_, fun f _ => O.range f, fun f _ => O.geo f,
    valid_cost s O w, fun f hf => O.enough f hf.1 hf.2, ?_, ?_, ?_⟩
  · intro f hf
    exact (O.retained f hf.1 hf.2).trans_ne one_ne_zero
  · intro f hf
    exact (bad f hf).elim le_of_lt (fun e => e.2.ge)
  · intro f hf ha
    exact (bad f hf).resolve_right (fun e => ha e.1)
  · intro u
    refine le_trans (le_of_eq ?_) (cap u)
    unfold Ledger.Cell.load
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : valid s O f <;> simp [Ledger.Cell.paid,localCell,h]

theorem lower_and_rigidity [Nonempty U] {w : Coeff} (hw : Calibrated s w) (cap : capacity s O) :
    0 ≤ (localCell s O w).energy ∧
    ((localCell s O w).energy = 0 →
      (∃ f, (localCell s O w).Accurate f) ∧
      ∀ f, A s (O.v f) ≠ 0 → (localCell s O w).Accurate f) := by
  have H := local_tests s O hw cap
  exact ⟨Ledger.Cell.energy_nonneg H, fun h =>
    ⟨Ledger.Cell.accurate_exists H h, Ledger.Cell.active_accurate H h⟩⟩

theorem selects [Nonempty U] {X : Type} {w : Coeff} (hw : Calibrated s w)
    (cap : capacity s O) (candidate : Ledger.Pattern X) (target : Set (Ledger.Pattern X))
    (charts : ∀ f, (localCell s O w).Accurate f → ∃ T : Ledger.Atlas F X,
      T.LocalGeometry (localCell s O w) candidate ∧ T.placed 0 f ∧ T.view 0 f ∈ target)
    (h : candidate ∉ target) : 0 < (localCell s O w).energy := by
  have H := local_tests s O hw cap
  exact lt_of_le_of_ne (Ledger.Cell.energy_nonneg H) fun e =>
    h (Ledger.zero_selects H e.symm candidate target charts)

theorem target_zero {w : Coeff} (hw : Calibrated s w) (cap : capacity s O)
    (size : Fintype.card U = s.m)
    (num : (Finset.univ.filter (fun f => A s (O.v f) ≠ 0)).card = s.g)
    (exactG : ∀ f, eval (O.v f) (O.G f) = 0)
    (sphere : ∀ f, eval (O.v f) s.o.normGap = 0)
    (active : ∀ f, A s (O.v f) ≠ 0 → accepts s (O.v f) ∧ O.gate f = 1) :
    (localCell s O w).energy = 0 := by
  apply Ledger.Cell.target_zero (local_tests s O hw cap) size
  · refine Eq.trans (congrArg Finset.card ?_) num
    ext f
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  · intro f hf
    obtain ⟨hacc,hgate⟩ := active f hf
    exact ⟨⟨(exactG f).trans_lt s.ε_pos,hacc⟩,hgate,exactG f⟩
  · intro f hf
    have ha : eval (O.v f) (s.o.poly s.o.pair) = 0 := not_not.mp hf
    change price s w _ _ _ = _
    rw [price,frame_eval]
    simp [Signals.rest,Signals.aligned,Signals.last,fromOrientation,ha,exactG,sphere]

omit [Fintype F] [Fintype U] [DecidableEq U] in
theorem price_degree (D : ℕ) (hh : 0 < s.h) (he : Even s.h) (hi : D ≤ 48)
    (ho : s.o.Valid s.h (D / s.h)) (hp : s.P.totalDegree ≤ selectorCost s.h)
    (w : Coeff) (a : ℝ) (G : Poly I) (hg : G.totalDegree ≤ 1) :
    5 + (Degree.frame s.o s.h ⟨a,w.M,w.b,w.l,w.c,reward s⟩ G s.P).totalDegree ≤ 105 :=
  (Nat.add_le_add_left (Degree.frame_degree _ ho _ _ _ hg hp) 5).trans
    (Degree.index_limit hh he hi)

end
end PairLab.Certificate
