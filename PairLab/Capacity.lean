module

public import PairLab.PairStabilizer
public import PairLab.Certificate
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

/-!
Incidences at one fixed physical beneficiary, followed by a uniform
compactness argument. A period and a slot are separate labels. The
candidate's periodic representatives are never used as physical points.
-/
namespace PairLab.Capacity
open PairStabilizer
open scoped Classical
noncomputable section

section Exact

variable {X Y B G F : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype B]
    [Group G] [DistribMulAction G X] {q : X →+ Y} {b : B → Y}

abbrev SlotPeriod (q : X →+ Y) (b : B → Y) := differences b × q.ker

def serves (hl : Liftable q b) (x y : X) (o : J G q b) (a : SlotPeriod q b) : Prop :=
  x + a.2.val + o.val • lift hl a.1 = y

/-- The displacement class selects a single slot. Once the slot is fixed,
the physical beneficiary, rather than its residue, fixes the period shift. -/
theorem unique_slot (full : Full b) (hl : Liftable q b)
    {x y : X} (hx : q x ∈ Occupied b) (hy : q y ∈ Occupied b) (o : J G q b) :
    ∃! a : SlotPeriod q b, serves hl x y o a := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
  have hd : q (y - x) ∈ differences b :=
    Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, by
      change b j - b i = q (y-x)
      rw [hi, hj, map_sub]⟩
  let z := o.val⁻¹ • (y-x)
  let w : differences b := ⟨q z, (moves_difference o⁻¹ _).mpr hd⟩
  have oz : o.val • z = y - x := smul_inv_smul _ _
  let t := y - x - o.val • lift hl w
  have ht : t ∈ q.ker := by
    rw [AddMonoidHom.mem_ker, show t = y-x-o.val • lift hl w from rfl,
      map_sub, sub_eq_zero, ← oz]
    exact (quotient_eq full o _ _).mpr (lift_eq hl w).symm
  refine ⟨(w, ⟨t, ht⟩), ?_, ?_⟩
  · change x + t + o.val • lift hl w = y
    unfold t
    abel
  · rintro ⟨v, s⟩ hv
    change x + s.val + o.val • lift hl v = y at hv
    have eq : s.val + o.val • lift hl v = y - x := by
      rw [← hv]
      abel
    have he : q (o.val • lift hl v) = q (o.val • z) := by
      rw [oz, ← eq, map_add, AddMonoidHom.mem_ker.mp s.property, zero_add]
    have vw : v = w := Subtype.ext ((lift_eq hl v).symm.trans ((quotient_eq full o _ _).mp he))
    subst v
    exact Prod.ext rfl (Subtype.ext (eq_sub_of_add_eq eq))

def Incidences (hl : Liftable q b) (x : F → X) (o : F → J G q b) (y : X) :=
  {a : F × SlotPeriod q b // serves hl (x a.1) y (o a.1) a.2}

def incidenceEquiv (full : Full b) (hl : Liftable q b)
    (x : F → X) (o : F → J G q b) (hx : ∀ i, q (x i) ∈ Occupied b)
    (y : X) (hy : q y ∈ Occupied b) : Incidences hl x o y ≃ F := by
  have uniq (i : F) := unique_slot full hl (hx i) hy (o i)
  refine Equiv.ofBijective (fun a => a.val.1) ⟨?_, ?_⟩
  · rintro ⟨⟨i,a⟩, ha⟩ ⟨⟨j,b'⟩, hb⟩ h
    change i = j at h
    subst j
    exact Subtype.ext (Prod.ext rfl ((uniq i).unique ha hb))
  · intro i
    obtain ⟨a, ha, _⟩ := uniq i
    exact ⟨⟨(i,a), ha⟩, rfl⟩

theorem exact_count [Fintype F] (full : Full b) (hl : Liftable q b)
    (x : F → X) (o : F → J G q b) (hx : ∀ i, q (x i) ∈ Occupied b)
    (y : X) (hy : q y ∈ Occupied b) :
    Nat.card (Incidences hl x o y) = Fintype.card F :=
  (Nat.card_congr (incidenceEquiv full hl x o hx y hy)).trans Nat.card_eq_fintype_card

end Exact

section Compact
variable {A R : Type} [MetricSpace A] [TopologicalSpace R]

def Separated {ι : Type} (η : ℝ) (x : ι → A) : Prop :=
  ∀ i j, i ≠ j → η ≤ dist (x i) (x j)

theorem Separated.injective {ι : Type} {η : ℝ} (pos : 0 < η) {x : ι → A}
    (h : Separated η x) : Function.Injective x := by
  intro i j eq
  by_contra ne
  exact pos.not_ge (by simpa [eq] using h i j ne)

/-- A tuple of physical vertex labels distinguishes each incidence
after recentering at the beneficiary. Particle spacing forces the same
separation of distinct tuples in the product metric. -/
theorem separated_frames {ι V P : Type} [Fintype V] {η : ℝ}
    {point : P → A} (spacing : Separated η point)
    {vertices : ι → V → P} (inj : Function.Injective vertices) :
    Separated η (fun i v => point (vertices i v)) := by
  intro i j ne
  obtain ⟨v, hv⟩ := Function.ne_iff.mp (inj.ne ne)
  exact (spacing _ _ hv).trans (dist_le_pi_dist (X := fun _ : V => A)
    (fun k => point (vertices i k)) (fun k => point (vertices j k)) v)

theorem compact_frames {K : Set A} (hK : IsCompact K) :
    IsCompact {x : Fin 5 → A | ∀ i, x i ∈ K} :=
  isCompact_pi_infinite fun _ => hK

private theorem compact_tuples {K : Set A} (hK : IsCompact K) (η : ℝ) (n : ℕ) :
    IsCompact {x : Fin n → A | (∀ i, x i ∈ K) ∧ Separated η x} := by
  have all : IsCompact {x : Fin n → A | ∀ i, x i ∈ K} :=
    isCompact_pi_infinite fun _ => hK
  have closed : IsClosed {x : Fin n → A | Separated η x} := by
    simp only [Separated, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  exact all.inter_right closed

/-- The reference parameter varies in a compact space. No continuity
of the list of exact realizations as the reference changes is needed. -/
theorem uniform {K : Set A} {B : Set R} (hK : IsCompact K) (hB : IsCompact B)
    (error : R → A → ℝ) (cont : Continuous (Function.uncurry error))
    (nn : ∀ r ∈ B, ∀ x ∈ K, 0 ≤ error r x) {η : ℝ} (pos : 0 < η) (g : ℕ)
    (zeros : ∀ r ∈ B, ∃ Z : Finset A, Z.card ≤ g ∧ ∀ x ∈ K, error r x = 0 → x ∈ Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ B, ∀ (ι : Type) [Fintype ι] (x : ι → A),
      (∀ i, x i ∈ K) → Separated η x → (∀ i, error r (x i) < δ) → Fintype.card ι ≤ g := by
  let S := B ×ˢ {x : Fin (g+1) → A | (∀ i, x i ∈ K) ∧ Separated η x}
  have compact : IsCompact S := hB.prod (compact_tuples hK η _)
  let total (s : R × (Fin (g+1) → A)) := ∑ i, error s.1 (s.2 i)
  have continuous : Continuous total := by
    unfold total
    apply continuous_finsetSum
    intro i _
    exact cont.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have positive (s) (hs : s ∈ S) : 0 < total s := by
    have nonneg := fun i => nn s.1 hs.1 (s.2 i) (hs.2.1 i)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => nonneg i) ?_
    intro he
    obtain ⟨Z, bound, cover⟩ := zeros s.1 hs.1
    have zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nonneg i).mp he.symm
    have large : (Finset.univ : Finset (Fin (g+1))).card ≤ Z.card :=
      Finset.card_le_card_of_injOn s.2
        (fun i hi => cover _ (hs.2.1 i) (zero i hi)) (hs.2.2.injective pos).injOn
    rw [Finset.card_univ, Fintype.card_fin] at large
    omega
  obtain ⟨m, hm, lower⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ S, m ≤ total s := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨s, hs, hmin⟩ := compact.exists_isMinOn h continuous.continuousOn
      exact ⟨_, positive s hs, fun y hy => hmin hy⟩
  let n : ℝ := Fintype.card (Fin (g+1))
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨m/n, div_pos hm hn, ?_⟩
  intro r hr ι inst x hx sep low
  by_contra! large
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (g+1)) ≤ Fintype.card ι by rw [Fintype.card_fin]; exact large)
  have here : (r, x ∘ j) ∈ S :=
    ⟨hr, fun i => hx _, fun i k ne => sep _ _ (j.injective.ne ne)⟩
  apply (lower _ here).not_gt
  calc
    total (r, x ∘ j) < ∑ _ : Fin (g+1), m/n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => low (j i)
    _ = m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']

/-- A fixed self-error with a finite zero set on a compact neighbourhood. -/
theorem uniform_count {K : Set A} (hK : IsCompact K)
    (error : A → ℝ) (cont : Continuous error) (nn : ∀ x ∈ K, 0 ≤ error x)
    {η : ℝ} (pos : 0 < η) (g : ℕ) (Z : Finset A) (size : Z.card ≤ g)
    (cover : ∀ x ∈ K, error x = 0 → x ∈ Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset A, (∀ x ∈ S, x ∈ K) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → η ≤ dist x y) →
      (∀ x ∈ S, error x < δ) → S.card ≤ g := by
  obtain ⟨δ, hd, bound⟩ := uniform hK (isCompact_singleton (x := (0 : ℝ)))
    (fun _ => error) (cont.comp continuous_snd) (fun _ _ => nn) pos g
    (fun _ _ => ⟨Z, size, cover⟩)
  refine ⟨δ, hd, ?_⟩
  intro S hs sep low
  rw [← Fintype.card_coe]
  exact bound 0 (Set.mem_singleton _) S Subtype.val (fun i => hs i.val i.property)
    (fun i j ne => sep _ i.property _ j.property (fun h => ne (Subtype.ext h)))
    (fun i => low _ i.property)

end Compact

section Transfer

variable {A R : Type} [MetricSpace A] [TopologicalSpace R]
    {K : Set A} {B : Set R} {error : R → A → ℝ} {η δ : ℝ} {g : ℕ}

def BoundAt (B : Set R) (K : Set A) (error : R → A → ℝ) (η δ : ℝ) (g : ℕ) : Prop :=
  ∀ r ∈ B, ∀ (ι : Type) [Fintype ι] (x : ι → A), (∀ i, x i ∈ K) →
    Separated η x → (∀ i, error r (x i) < δ) → Fintype.card ι ≤ g

omit [TopologicalSpace R] in
theorem BoundAt.shrink (h : BoundAt B K error η δ g) {ε : ℝ} (he : ε ≤ δ) :
    BoundAt B K error η ε g :=
  fun r hr ι _ x hx hs low => h r hr ι x hx hs fun i => (low i).trans_le he

/-- At zero error the local geometry supplies a realization in a *common*
reference target. It need not assert any bound on how many such realizations
there are. The physical slot-period uniqueness supplies the bound. -/
theorem uniform_exact {X Y J₀ G F : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype J₀] [Group G] [DistribMulAction G X] [Fintype F]
    {q : X →+ Y} {b : J₀ → Y} (full : Full b) (hl : Liftable q b)
    (root : F → X) (o : F → J G q b) (hx : ∀ i, q (root i) ∈ Occupied b)
    (y : R → X) (hy : ∀ r ∈ B, q (y r) ∈ Occupied b)
    (hK : IsCompact K) (hB : IsCompact B)
    (cont : Continuous (Function.uncurry error))
    (nn : ∀ r ∈ B, ∀ a ∈ K, 0 ≤ error r a) (pos : 0 < η)
    (realize : ∀ r, Incidences hl root o (y r) → A)
    (exact_view : ∀ r ∈ B, ∀ a ∈ K, error r a = 0 →
      ∃ i, realize r i = a) :
    ∃ δ : ℝ, 0 < δ ∧ BoundAt B K error η δ (Fintype.card F) := by
  apply uniform hK hB error cont nn pos
  intro r hr
  let e := incidenceEquiv full hl root o hx (y r) (hy r hr)
  let images : F → A := fun i => realize r (e.symm i)
  refine ⟨Finset.univ.image images,
    Finset.card_image_le.trans (Finset.card_univ.le), ?_⟩
  intro a ha hz
  obtain ⟨i, rfl⟩ := exact_view r hr a ha hz
  exact Finset.mem_image.mpr ⟨e i, Finset.mem_univ _, by simp [images]⟩

variable {F P : Type} [Fintype F] [DecidableEq P]
omit [TopologicalSpace R]

/-- The second index distinguishes multiple incidences of the same
beneficiary in the same candidate frame orbit. -/
abbrev Tickets (slots : F → List P) (p : P) := Σ f : F, Fin ((slots f).count p)

theorem ticket_count (slots : F → List P) (p : P) :
    Fintype.card (Tickets slots p) = ∑ f, (slots f).count p := by
  simp only [Tickets, Fintype.card_sigma, Fintype.card_fin]

def Realized (B : Set R) (K : Set A) (error : R → A → ℝ) (η δ : ℝ)
    (slots : F → List P) : Prop :=
  ∀ p : P, ∃ r ∈ B, ∃ x : Tickets slots p → A, (∀ i, x i ∈ K) ∧
    Separated η x ∧ ∀ i, error r (x i) < δ

theorem slots_bound (h : BoundAt B K error η δ g)
    {slots : F → List P} (view : Realized B K error η δ slots) (p : P) :
    (∑ f, (slots f).count p) ≤ g := by
  obtain ⟨r, hr, x, hx, hs, low⟩ := view p
  rw [← ticket_count]
  exact h r hr _ x hx hs low

theorem ledger_capacity {L : Ledger.Cell F P} (h : BoundAt B K error η δ L.g)
    (view : Realized B K error η δ L.paid) (p : P) : L.load p ≤ L.g :=
  slots_bound h view p

open Certificate

theorem certificate_capacity {I J W : Type} {s : Scheme I J W}
    {O : Observations s F P} (h : BoundAt B K error η δ s.g)
    (view : Realized B K error η δ (fun f => if valid s O f then O.slots f else [])) :
    capacity s O :=
  slots_bound h view

/-- With a threshold fixed in advance, recenter each ordered frame at
the actual beneficiary. Only injectivity of the vertex labels, physical
spacing and local error bounds have to be checked on each competitor. -/
theorem certificate_of_vertices {I J W E Pts : Type} [MetricSpace E]
    {s : Scheme I J W} {O : Observations s F P} {K : Set E}
    {cost : R → (Fin 5 → E) → ℝ}
    (h : BoundAt B {a | ∀ i, a i ∈ K} cost η δ s.g) (he : s.ε ≤ δ)
    (local_view : ∀ p : P, ∃ r ∈ B, ∃ (point : Pts → E)
      (vertices : Tickets (fun f => if valid s O f then O.slots f else []) p → Fin 5 → Pts),
      Separated η point ∧ Function.Injective vertices ∧
      (∀ i j, point (vertices i j) ∈ K) ∧ (∀ i, cost r (point ∘ vertices i) < s.ε)) :
    capacity s O := by
  apply certificate_capacity (h.shrink he)
  intro p
  obtain ⟨r, hr, point, vertices, spacing, inj, inside, low⟩ := local_view p
  exact ⟨r, hr, fun i => point ∘ vertices i, inside, separated_frames spacing inj, low⟩

end Transfer

end
end PairLab.Capacity
