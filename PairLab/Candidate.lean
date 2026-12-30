module

public import PairLab.Construction
public import PairLab.Detection

@[expose] public section

namespace PairLab.Candidate
open FrameWindow Template PhysicalLaw OrbitLaw Packing Geometry Certificate
open scoped Classical
noncomputable section

variable {E B I Λ W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [AddCommGroup Λ] {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
  {v : Fin 3 → Space} {t : ℤ} (p : Plan L a v t) (C : Cell I Λ E)

def cloud := Set.range C.y

omit [InnerProductSpace ℝ E] [Fintype I] in
theorem label_inj : Function.Injective C.y := C.distinct

omit [InnerProductSpace ℝ E] in
theorem finite : Detection.FiniteBalls (cloud C) := by
  intro x R
  let Y (i : I) := {u | ‖C.shift u‖ ≤ R + dist x (C.site i)}
  have hf : (⋃ i, (fun u => C.y (i,u)) '' Y i).Finite :=
    Set.finite_iUnion fun i => (C.finite _).image _
  apply hf.subset
  rintro _ ⟨⟨⟨i,u⟩,rfl⟩,hd⟩
  refine Set.mem_iUnion.mpr ⟨i,u,?_,rfl⟩
  have h := (dist_triangle (C.y (i,u)) x (C.site i)).trans (add_le_add_left hd _)
  rw [dist_eq_norm,Cell.y,add_sub_cancel_left] at h
  exact h

omit [InnerProductSpace ℝ E] [Fintype I] in
theorem point_dist (z : I × Λ) (i : I) :
    dist (C.y z) (C.y (i,0)) = ‖C.disp i z.1 z.2‖ := by
  rw [dist_eq_norm,Cell.disp,show C.y (i,0) = C.site i by simp [Cell.y]]

abbrev Listed (I Λ : Type) := Σ _ : I, OrbitLaw.Frame (I × Λ)
def u (f : Listed I Λ) := C.y ∘ f.2
def region (i : I) := C.ball p.params.reach i

def entries := Finset.univ.sigma fun i => headed (i,0) (region p C i)
def running := (entries p C).filter fun f =>
  gate (template L v t) p.params.cutoffRad (u C f) ≠ 0

theorem running_iff (f : Listed I Λ) :
    f ∈ running p C ↔ f.2 0 = (f.1,0) ∧ p.active p.params.cutoffRad (u C f) := by
  rw [running,Finset.mem_filter,entries,Finset.mem_sigma,mem_headed]
  constructor
  · exact fun h => ⟨h.1.2.2,p.small,min_le_right ..,h.2⟩
  · rintro ⟨hr,h⟩
    refine ⟨⟨Finset.mem_univ _,fun i => ?_,hr⟩,h.2.2⟩
    have hv := Params.vertex p.sound (u:=u C f) h.2.2 i
    simp only [u,Function.comp_apply,hr,point_dist] at hv
    exact (C.mem_ball _ _ _).mpr hv

variable (s : Scheme Space Space W) (w : Coeff) (c : ℝ)

def contribution (f : Listed I Λ) :=
  (p.params.law s w c).localPrice C.y (u C f) (region p C f.1)

def total :=
  (Fintype.card I : ℝ) + ∑ i, fee (p.params.law s w c) C.y (i,0) (region p C i)

theorem total_eq : total p C s w c =
    Fintype.card I + (∑ f ∈ running p C, contribution p C s w c f) +
      c * C.pressure p.params.ρ (Packing.window p.params.ρ) 104 := by
  unfold total region
  rw [charge_cell _ _ _ p.sound,←add_assoc]
  have eq : ∑ f ∈ running p C, contribution p C s w c f =
      ∑ f ∈ entries p C, contribution p C s w c f := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f he hn
    have hz : gate (template L v t) p.params.cutoffRad (u C f) = 0 :=
      not_ne_iff.mp (fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩))
    simp only [contribution,EnergyLaw.Law.localPrice,EnergyLaw.Law.cost,price,Penalty.frame_eval]
    rw [show (p.params.law s w c).gate (u C f) = 0 from hz,zero_mul]
  rw [eq,entries,Finset.sum_sigma]
  rfl

theorem outside {z : Fin 5 → E} (act : p.active p.params.cutoffRad z)
    (y : E) (far : p.outer < dist y (z 0)) :
    (∀ i, p.params.weight z y i = 0) ∧ p.params.error z y = 0 := by
  obtain ⟨g,_,close⟩ := (p.close act).placement
  have zero (i : Space) (hi : i ∈ p.Q) : p.params.probe z y i = 0 := by
    apply FlatWindows.vanishes p.positive.le (show p.ε < 2*p.ε by linarith [p.positive])
    let d := L.equivFun.symm i
    have ht := dist_triangle y (T p.basis z d) (z 0)
    have hu := dist_triangle (T p.basis z d) (z 0 + g d) (z 0)
    rw [dist_eq_norm (z 0 + g d),add_sub_cancel_left,g.norm_map] at hu
    have hi' : ‖d‖ + 3*p.ε ≤ p.R := p.inset i hi
    change 2*p.ε ≤ dist y (T p.basis z d)
    have hclose := close d (Finset.mem_image_of_mem _ hi)
    linarith only [hu,ht,hi',hclose,far,p.collar]
  constructor
  · intro i
    by_cases h : i ∈ p.Q
    · exact (p.params.weight_in _ _ _ h).trans (zero _ h)
    · exact p.params.weight_out _ _ _ h
  · unfold Params.error Params.miss
    rw [show p.params.inner = p.R by rfl,show p.params.outer = p.outer by rfl,FlatWindows.vanishes p.radius_pos.le p.collar far.le,zero_mul,zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [zero _ i.property,zero_mul]

theorem sum_on_pool (f : running p C) (φ : E → ℝ)
    (zero : ∀ y, p.outer < dist y (u C f.val 0) → φ y = 0) :
    (∑ z ∈ region p C f.val.1, φ (C.y z)) =
      ∑ y : Detection.pool (finite C) (u C f.val 0) p.outer, φ y.val := by
  have h0 : u C f.val 0 = C.y (f.val.1,0) :=
    congrArg C.y ((running_iff p C _).mp f.property).1
  let P := Detection.pool (finite C) (u C f.val 0) p.outer
  have sub : P ⊆ (region p C f.val.1).image C.y := by
    intro y hy
    obtain ⟨⟨z,rfl⟩,hz⟩ := (Detection.mem_pool ..).mp hy
    rw [h0,point_dist] at hz
    exact Finset.mem_image.mpr ⟨z,(C.mem_ball ..).mpr
      (hz.trans (le_max_left _ _)),rfl⟩
  rw [Finset.sum_coe_sort _ φ, ← Finset.sum_image (label_inj C).injOn]
  symm
  apply Finset.sum_subset sub
  intro y hy hn
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
  exact zero _ (lt_of_not_ge fun le => hn ((Detection.mem_pool ..).mpr ⟨⟨z,rfl⟩,le⟩))

theorem read_contribution (f : running p C) :
    contribution p C s w c f.val =
      price s w (gate (template L v t) p.params.cutoffRad (u C f.val))
        (MvPolynomial.C (Detection.scene p (finite C) (u C f.val)).penalty)
        (Detection.read p (finite C) (u C f.val)) := by
  let a := u C f.val
  let pool := Detection.pool (finite C) (a 0) p.outer
  let y := fun i : pool => i.val
  have active := ((running_iff p C _).mp f.property).2
  refine Eq.trans ?_ (p.local_price s w c a y)
  unfold contribution EnergyLaw.Law.localPrice
  apply congrArg₂ ((p.params.law s w c).cost a)
  · exact funext fun i => sum_on_pool p C f (fun z => p.params.weight a z i)
      fun z far => (outside p active z far).1 i
  · exact congrArg (_ + ·) (sum_on_pool p C f (p.params.error a) fun z far =>
      (outside p active z far).2)

open Periodic WindowInputs FrameWindow

/-- A compact description of the facts used on a single competitor.
The parameter δ controls only the geometric error of a frame. -/
structure Tests [Fintype B] (p : Plan L a v t) (s : Scheme Space Space W) (w : Coeff) : Prop where
  calibrated : Calibrated s w
  threshold : s.ε ≤ FlatWindows.threshold p.ε
  discrete : s.S = table p.Q
  bounds : s.K = cube p.Q
  keep : ∀ y ∈ s.S, accepts s y → A s y = 1
  seats : ∀ y ∈ s.S, accepts s y → (filled a y).card = s.m

def scan (f : running p C) := Detection.scene p (finite C) (u C f.val)
def measure (f : running p C) := Detection.read p (finite C) (u C f.val)
def light (f : running p C) := gate (template L v t) p.params.cutoffRad (u C f.val)

theorem lights (f : running p C) : 0 < light p C f ∧ light p C f ≤ 1 :=
  ⟨lt_of_le_of_ne (gate_bounds ..).1 ((Finset.mem_filter.mp f.property).2).symm,
    (gate_bounds ..).2⟩

theorem scan_spaced (apart : Detection.Apart (cloud C) p.ε) (f : running p C) :
    (scan p C f).Spaced :=
  Detection.spaced p (finite C) apart ((running_iff p C _).mp f.property).2

variable [Fintype B] {p C s w}

def passes (p : Plan L a v t) (C : Cell I Λ E) (s : Scheme Space Space W)
    (f : running p C) :=
  (scan p C f).penalty < s.ε ∧ accepts s (measure p C f)

variable (ok : Tests p s w) (apart : Detection.Apart (cloud C) p.ε)

include ok apart in
theorem bits (f : running p C) (h : (scan p C f).penalty < s.ε) : measure p C f ∈ s.S := by
  rw [ok.discrete]
  exact in_table (scan_spaced p C apart f) (h.trans_le ok.threshold)

def events (ok : Tests p s w) (apart : Detection.Apart (cloud C) p.ε)
    (ticket : running p C → Space → I) : Observations s (running p C) I where
  gate := light p C
  G f := MvPolynomial.C (scan p C f).penalty
  v := measure p C
  slots f := (filled a (measure p C f)).toList.map (ticket f)
  bounded f := by rw [ok.bounds]; exact in_cube (scan_spaced p C apart f)
  range := lights p C
  geo f := by rw [MvPolynomial.eval_C]; exact FlatWindows.Scene.nonneg (scan_spaced p C apart f)
  discrete f h := bits ok apart f (by rwa [MvPolynomial.eval_C] at h)
  retained f h := ok.keep _ (bits ok apart f (by rwa [MvPolynomial.eval_C] at h))
  enough f h ha := by
    rw [List.length_map,Finset.length_toList]
    exact (ok.seats _ (bits ok apart f (by rwa [MvPolynomial.eval_C] at h)) ha).ge

def listFor (f : running p C) (s : Scheme Space Space W) :=
  if passes p C s f then filled a (measure p C f) else ∅

abbrev slot (p : Plan L a v t) (C : Cell I Λ E) (s : Scheme Space Space W) :=
  Σ f : running p C, ↥(listFor f s)

theorem slot_spec (z : slot p C s) :
    passes p C s z.1 ∧ z.2.val ∈ filled a (measure p C z.1) := by
  have h := z.2.property
  unfold listFor at h
  split at h
  · exact ⟨‹_›,h⟩
  · simp at h

include ok apart in
theorem give : ∃ point : slot p C s → I × Λ,
    ∀ z, dist (C.y (point z)) (T p.basis (u C z.1.val) (L.equivFun.symm z.2.val)) < p.ε := by
  refine Classical.axiomOfChoice (α:=slot p C s) (β:=fun _ => I × Λ)
    (r:=fun z y => dist (C.y y) (T p.basis (u C z.1.val) (L.equivFun.symm z.2.val)) < p.ε) ?_
  intro z
  obtain ⟨pass,mem⟩ := slot_spec z
  obtain ⟨j,hj,k,hk,_⟩ := one_at_slot (scan_spaced p C apart z.1)
    (pass.1.trans_le ok.threshold) a _ mem
  have hy := ((Detection.mem_pool (finite C) (u C z.1.val 0) p.outer k.val).mp k.property).1
  obtain ⟨q,hq⟩ := hy
  refine ⟨q,?_⟩
  rw [hq,← hj]
  exact hk

variable [DecidableEq I]

def toTicket (g : slot p C s → I × Λ) (f : running p C) (x : Space) : I :=
  if h : x ∈ listFor f s then (g ⟨f,x,h⟩).1 else f.val.1

omit [DecidableEq I] in
theorem valid_iff (f : running p C) (t : running p C → Space → I) :
    valid s (events ok apart t) f ↔ passes p C s f := by
  simp only [valid,events,MvPolynomial.eval_C,passes]

omit [Fintype I] in
private theorem count_entries {Z : Type} (D : Finset Z) (h : Z → I) (i : I) :
    (D.toList.map h).count i = ∑ z : D, if h z.val = i then 1 else 0 := by
  have eq : (D.toList.map h).count i = (D.toList.countP fun z => decide (h z = i)) := by
    rw [List.count_eq_countP,List.countP_map]
    congr 1

  rw [eq, ← D.nodup_toList.card_eq_countP (P := fun z => h z = i),
    Finset.toList_toFinset,Finset.sum_coe_sort D (fun z => if h z = i then (1:ℕ) else 0),
    Finset.sum_boole,Nat.cast_id]

abbrev paid (g : slot p C s → I × Λ) (i : I) :=
    {z : slot p C s // (g z).1 = i}

theorem tally (g : slot p C s → I × Λ) (i : I) :
    Fintype.card (paid g i) =
      ∑ f, (if valid s (events ok apart (toTicket g)) f
        then (events ok apart (toTicket g)).slots f else []).count i := by
  unfold paid
  rw [Fintype.card_subtype]
  have aux (Z : Type) [Fintype Z] (b : Z → Prop) [DecidablePred b] :
      (Finset.univ.filter b).card = ∑ z, if b z then (1:ℕ) else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
  rw [aux]
  unfold slot
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  have eq : (if valid s (events ok apart (toTicket g)) f then
      (events ok apart (toTicket g)).slots f else []) =
      ((listFor f s).toList.map (toTicket g f)) := by
    rw [valid_iff, listFor]
    split
    · rfl
    · simp
  rw [eq, count_entries]
  apply Finset.sum_congr rfl
  intro z _
  simp only [toTicket,dite_eq_left z.property]

def TestCount (p : Plan L a v t) (C : Cell I Λ E) (s : Scheme Space Space W) : Prop :=
  ∀ g : slot p C s → I × Λ, (∀ z,
    dist (C.y (g z)) (T p.basis (u C z.1.val) (L.equivFun.symm z.2.val)) < p.ε) →
    ∀ i, Fintype.card (paid g i) ≤ s.g

def Exact (p : Plan L a v t) (C : Cell I Λ E) (s : Scheme Space Space W)
    (f : running p C) : Prop :=
  passes p C s f ∧ (scan p C f).penalty = 0

include ok apart in
theorem ledger (count : TestCount p C s) :
    0 ≤ total p C s w 0 ∧ (total p C s w 0 = 0 →
      ((Nonempty I → ∃ f : running p C, A s (measure p C f) ≠ 0) ∧
        ∀ f : running p C, A s (measure p C f) ≠ 0 → Exact p C s f)) := by
  classical
  obtain ⟨g,hg⟩ := give ok apart
  let O := events ok apart (toTicket g)
  let D := localCell s O w
  have cap : capacity s O := by
    intro i
    exact (tally ok apart g i) ▸ count g hg i
  have H := local_tests s O ok.calibrated cap
  have val : total p C s w 0 = D.energy := by
    rw [total_eq,zero_mul,add_zero,Ledger.Cell.energy,← Finset.sum_coe_sort]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun f _ => read_contribution p C s w 0 f)
  rw [val]
  refine ⟨Ledger.Cell.energy_nonneg H,fun hz => ⟨?_,?_⟩⟩
  · intro inst
    obtain ⟨f,hf⟩ := Ledger.Cell.accurate_exists H hz
    exact ⟨f,H.retained f hf.1⟩
  · intro f hf
    obtain ⟨good,_,geo⟩ := Ledger.Cell.active_accurate H hz f hf
    change MvPolynomial.eval (measure p C f) (MvPolynomial.C (scan p C f).penalty) = 0 at geo
    rw [MvPolynomial.eval_C] at geo
    exact ⟨(valid_iff ok apart f _).mp good,geo⟩

end
end PairLab.Candidate
