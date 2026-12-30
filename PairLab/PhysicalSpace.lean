module

public import PairLab.Primitive

@[expose] public section

/-!
Real-space versions of the primitive-cell conclusions. Space is expressed
in the orthogonal crystal basis, with the physical squared length given by
the Gram form. An ambient motion is a bijection preserving all pairwise
distances, with no orientation restriction.
-/
namespace PairLab.PhysicalSpace
open Geometry Physical Cluster Primitive
open scoped Classical
noncomputable section

def crystal (δ : Bool) : Set Space := {p | ∃ r, pattern δ r = 1 ∧ embed r = p}

def RealPeriod (δ : Bool) (v : Space) : Prop :=
  ∀ p : Space, p ∈ crystal δ ↔ p + v ∈ crystal δ

theorem embed_inj : Function.Injective embed := by
  intro r s h
  funext i
  exact_mod_cast (show (r i : ℝ) = s i from congrFun h i)

theorem embed_add (r s : Lattice) : embed (r + s) = embed r + embed s := by
  funext i
  simp [embed]

theorem mem_crystal (δ : Bool) (r : Lattice) : embed r ∈ crystal δ ↔ pattern δ r = 1 := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact embed_inj he ▸ hs
  · exact fun h => ⟨r, h, rfl⟩

theorem nonempty (δ : Bool) : (crystal δ).Nonempty := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (count_pos δ reps_ok)
  have ho := ((mem_tuples δ reps_ok 0 x).mp (choose_id hx).1).2.2.2
  exact ⟨embed (x 0), (mem_crystal δ _).mpr (ho 0)⟩

theorem period_embed_iff (δ : Bool) (t : Lattice) : RealPeriod δ (embed t) ↔ Period δ t := by
  constructor
  · intro ht r
    have h := ht (embed r)
    rw [← embed_add, mem_crystal, mem_crystal] at h
    rcases pattern_binary δ r with h₀ | h₀ <;> rcases pattern_binary δ (r + t) with h₁ | h₁ <;>
      simp [h₀, h₁] at h ⊢
  · intro ht p
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r + t, (ht r).trans hr, embed_add r t⟩
    · rintro ⟨r, hr, he⟩
      refine ⟨r - t, ?_, ?_⟩
      · rw [← ht (r - t), sub_add_cancel, hr]
      · rw [embed_sub, he, add_sub_cancel_right]

/-- No additional real translation can identify two cluster orbits. -/
theorem all_periods (δ : Bool) (v : Space) :
    RealPeriod δ v ↔ ∃ t : Lattice, Period δ t ∧ embed t = v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := nonempty δ
    obtain ⟨s, _, hs⟩ := (h p).mp hp
    obtain ⟨r, _, hr⟩ := hp
    have he : embed (s - r) = v := by rw [embed_sub, hr, hs, add_sub_cancel_left]
    exact ⟨_, (period_embed_iff δ _).mp (he.symm ▸ h), he⟩
  · rintro ⟨t, ht, rfl⟩
    exact (period_embed_iff δ t).mpr ht

theorem full_rank_periods :
    ∃ N : ℕ, 0 < N ∧ ∀ (δ : Bool) (r : Lattice), RealPeriod δ (embed (N • r)) := by
  let N := CRT.periodX * CRT.periodY * CRT.periodZ
  refine ⟨N, by decide, ?_⟩
  intro δ r
  apply (period_embed_iff δ _).mpr
  refine period_residue ?_ (period_zero δ)
  have hx : (N : ZMod CRT.periodX) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by decide)
  have hy : (N : ZMod CRT.periodY) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by decide)
  have hz : (N : ZMod CRT.periodZ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by decide)
  simp only [CRT.reducePoint, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, Int.cast_mul,
    Int.cast_natCast, hx, hy, hz, zero_mul, Int.cast_zero]

theorem finite_ball (δ : Bool) (R : ℝ) :
    {x ∈ crystal δ | sqLength crystalGram x ≤ R}.Finite := by
  apply ((finite_lattice_ball R).image embed).subset
  rintro x ⟨⟨r, _, rfl⟩, hx⟩
  exact ⟨r, hx, rfl⟩

variable {n : ℕ}

def SameSupport (δ : Bool) (x y : Shape n) : Prop :=
  ∃ v, RealPeriod δ v ∧ ∀ p : Space, p ∈ Set.range x ↔ p + v ∈ Set.range y

private theorem embed_range (x : Positions n) (r : Lattice) :
    embed r ∈ Set.range (embed ∘ x) ↔ r ∈ Set.range x :=
  ⟨fun ⟨i, h⟩ => ⟨i, embed_inj h⟩, fun ⟨i, h⟩ => ⟨i, congrArg embed h⟩⟩

theorem support_iff (δ : Bool) (x y : Positions n) :
    SameSupport δ (embed ∘ x) (embed ∘ y) ↔
      ∃ t, Period δ t ∧ ∀ p, p ∈ Set.range x ↔ p + t ∈ Set.range y := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨t, ht, rfl⟩ := (all_periods δ v).mp hv
    refine ⟨t, ht, fun p => ?_⟩
    simpa only [← embed_add, embed_range] using h (embed p)
  · rintro ⟨t, ht, h⟩
    refine ⟨embed t, (period_embed_iff δ t).mpr ht, fun p => ?_⟩
    constructor
    · rintro ⟨i, rfl⟩
      rw [Function.comp_apply, ← embed_add, embed_range]
      exact (h (x i)).mp ⟨i, rfl⟩
    · rintro ⟨i, he⟩
      change embed (y i) = p + embed t at he
      have hp : embed (y i - t) = p := by rw [embed_sub, he, add_sub_cancel_right]
      rw [← hp, embed_range]
      exact (h _).mpr ⟨i, (sub_add_cancel _ _).symm⟩

/-- An arbitrary occupied real cluster has exactly one listing in the
primitive sum, up to translation of its unordered support by a real period. -/
theorem representative [NeZero n] {r : Reps} (hr : SectionOK r)
    {δ : Bool} {x : Shape n} (hi : Function.Injective x) (hx : ∀ i, x i ∈ crystal δ)
    {R : ℝ} (hd : ∀ i j, dist2 x i j ≤ R) :
    ∃! y, y ∈ base δ (tuples n δ r R) ∧ SameSupport δ x (embed ∘ y) := by
  choose a ha he using hx
  have heq : embed ∘ a = x := funext he
  have hai : Function.Injective a :=
    fun i j h => hi ((he i).symm.trans ((congrArg embed h).trans (he j)))
  rw [← heq] at hd ⊢
  simp only [support_iff]
  exact physical_representative hr hai hd ha

def IsMotion (F : Space ≃ Space) : Prop :=
  ∀ x y, sqLength crystalGram (F x - F y) = sqLength crystalGram (x - y)

def Invariant (K : Kernel n) : Prop :=
  ∀ F : Space ≃ Space, IsMotion F → ∀ x, K (F ∘ x) = K x

theorem metric_invariant {K : Kernel n} (hk : Cluster.Metric K) : Invariant K :=
  fun _ h x => hk _ _ fun i j => h (x i) (x j)

theorem not_congruent_real :
    ¬ ∃ F : Space ≃ Space, IsMotion F ∧ ∀ p, p ∈ crystal false ↔ F p ∈ crystal true := by
  rintro ⟨F, hm, maps⟩
  have step (r : Occupied false) : ∃ s : Occupied true, embed s.val = F (embed r.val) := by
    obtain ⟨t, ht, he⟩ := (maps _).mp ((mem_crystal false _).mpr r.property)
    exact ⟨⟨t, ht⟩, he⟩
  choose f hf using step
  have inj : Function.Injective f := by
    intro r s h
    apply Subtype.ext
    apply embed_inj
    apply F.injective
    rw [← hf, ← hf, h]
  have sur : Function.Surjective f := by
    intro s
    obtain ⟨p, hp⟩ := F.surjective (embed s.val)
    obtain ⟨r, hr, rfl⟩ := (maps p).mpr (hp.symm ▸ (mem_crystal true _).mpr s.property)
    exact ⟨⟨r, hr⟩, Subtype.ext (embed_inj ((hf _).trans hp))⟩
  apply not_congruent spatial_action
  refine ⟨Equiv.ofBijective f ⟨inj, sur⟩, ?_⟩
  intro u v
  change _ = sqLength crystalGram (embed ((f u).val - (f v).val))
  rw [embed_sub, embed_sub, hf, hf, hm]

private theorem signs_twice {e : Lattice} (he : Signs e) (x : Space) :
    embed e * (embed e * x) = x := by
  funext k
  rcases he k with h | h <;> simp [embed, h]

def signedMotion (e t : Lattice) (he : Signs e) : Space ≃ Space where
  toFun x := embed e * x + embed t
  invFun y := embed e * (y - embed t)
  left_inv x := by simp only [add_sub_cancel_right, signs_twice he]
  right_inv y := by simp only [signs_twice he, sub_add_cancel]

theorem signed_isometry (e t : Lattice) (he : Signs e) : IsMotion (signedMotion e t he) := by
  intro x y
  change sqLength crystalGram (embed e * x + embed t - (embed e * y + embed t)) = _
  rw [add_sub_add_right_eq_sub, ← mul_sub]
  have sq (k : Fin 3) : (embed e * (x - y)) k ^ 2 = (x - y) k ^ 2 := by
    rcases he k with h | h <;> simp [embed, h]
    ring
  simp only [sqLength, sq]

/-- The rigidity statement is needed only on the parent lattice. It
applies to planar and collinear tuples as well as full-dimensional ones. -/
theorem invariant_on_lattice {K : Kernel n} (hK : Invariant K) (x y : Positions n)
    (h : dist2 (embed ∘ x) = dist2 (embed ∘ y)) :
    K (embed ∘ x) = K (embed ∘ y) := by
  have hd (i j : Fin n) : sqLength crystalGram (embed (x i - x j)) =
      sqLength crystalGram (embed (y i - y j)) := by
    rw [← dist2_lattice, ← dist2_lattice, h]
  obtain ⟨e, t, he, hy⟩ := table_rigidity crystalGram_independent x y hd
  have H : signedMotion e t he ∘ (embed ∘ x) = embed ∘ y := by
    funext i k
    change (e k : ℝ) * (x i k : ℝ) + (t k : ℝ) = (y i k : ℝ)
    rw [hy, Int.cast_add, Int.cast_mul]
  rw [← H]
  exact (hK _ (signed_isometry e t he) _).symm

/-- The auxiliary extension is used solely for comparing lattice energies.
Its value off the lattice distance tables is set to zero. -/
def tableValue (K : Kernel n) (D : Fin n → Fin n → ℝ) : ℝ :=
  if h : ∃ a : Positions n, dist2 (embed ∘ a) = D then K (embed ∘ h.choose) else 0

def extension (K : Kernel n) : Kernel n := fun x => tableValue K (dist2 x)

theorem extension_metric (K : Kernel n) : Cluster.Metric (extension K) :=
  fun _ _ h => congrArg (tableValue K) (funext fun i => funext (h i))

theorem extension_on_lattice {K : Kernel n} (hK : Invariant K) (a : Positions n) :
    extension K (embed ∘ a) = K (embed ∘ a) := by
  have h : ∃ b : Positions n, dist2 (embed ∘ b) = dist2 (embed ∘ a) := ⟨a, rfl⟩
  rw [extension, tableValue, dite_eq_left h]
  exact invariant_on_lattice hK _ a h.choose_spec

theorem extension_symmetric {K : Kernel n} (hK : Invariant K) (hs : Cluster.Symmetric K) :
    Cluster.Symmetric (extension K) := by
  intro x σ
  by_cases h : ∃ a : Positions n, dist2 (embed ∘ a) = dist2 x
  · obtain ⟨a, ha⟩ := h
    have he := extension_metric K (embed ∘ a) x (fun i => congrFun (congrFun ha i))
    have hp : extension K (embed ∘ (a ∘ σ)) = extension K (x ∘ σ) :=
      extension_metric K _ _ (fun i j => congrFun (congrFun ha (σ i)) (σ j))
    rw [← hp, ← he, extension_on_lattice hK, extension_on_lattice hK]
    exact hs (embed ∘ a) σ
  · have h' : ¬ ∃ b : Positions n, dist2 (embed ∘ b) = dist2 (x ∘ σ) := by
      rintro ⟨b, hb⟩
      apply h
      refine ⟨b ∘ σ.symm, ?_⟩
      funext i j
      simpa only [dist2, Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun (congrFun hb (σ.symm i)) (σ.symm j)
    simp only [extension, tableValue, dite_eq_right h', dite_eq_right h]

variable [NeZero n]

theorem extension_energy {K : Kernel n} (hK : Invariant K) (δ : Bool) (r : Reps) (R : ℝ) :
    perAtom (extension K) δ r R = perAtom K δ r R := by
  simp only [perAtom, cellSum, extension_on_lattice hK]

/-- The original ambient kernel is used on both sides. No smoothness
assumption on the auxiliary extension is needed for the tie. -/
theorem tie {K : Kernel n} (hK : Invariant K) (hs : Cluster.Symmetric K)
    (small : n ≤ 31) {r t : Reps} (hr : SectionOK r) (ht : SectionOK t) (R : ℝ) :
    perAtom K false r R = perAtom K true t R := by
  rw [← extension_energy hK, ← extension_energy hK]
  exact primitive_tie (extension_metric K) (extension_symmetric hK hs) small hr ht R

theorem change_section {K : Kernel n} (hk : Cluster.Metric K) (hs : Cluster.Symmetric K)
    (δ : Bool) {r t : Reps} (hr : SectionOK r) (ht : SectionOK t) (R : ℝ) :
    perAtom K δ r R = perAtom K δ t R := by
  have h : ordered K δ r R = ordered K δ t R := by
    rw [ordered_total hk δ hr, ordered_total hk δ ht]
  rw [factorial hk hs δ hr, factorial hk hs δ ht] at h
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← common_eq_primitive hk hs δ hr, ← common_eq_primitive hk hs δ ht,
    Cluster.energy, Cluster.energy, mul_left_cancel₀ hn h]

theorem gap {r t : Reps} (hr : SectionOK r) (ht : SectionOK t) :
    perAtom potential32 false r radiusSq - perAtom potential32 true t radiusSq =
      1 / (8 * (particles false : ℝ)) := by
  rw [change_section potential32_properties.2.1 potential32_properties.1 true ht hr]
  exact primitive_gap hr

theorem mixture {I : Type} [Fintype I] (m : I → ℕ) [∀ i, NeZero (m i)]
    (K : ∀ i, Kernel (m i)) (bound : I → ℝ)
    (hm : ∀ i, Invariant (K i)) (hs : ∀ i, Cluster.Symmetric (K i))
    (small : ∀ i, m i ≤ 31) {r t : Reps} (hr : SectionOK r) (ht : SectionOK t) :
    (∑ i, perAtom (K i) false r (bound i)) = ∑ i, perAtom (K i) true t (bound i) :=
  Finset.sum_congr rfl fun i _ => tie (hm i) (hs i) (small i) hr ht _

/-- The first order distinguishing this fixed pair, for real-space
isometry-invariant interactions and the full translation periods. -/
theorem exact_threshold :
    (∀ δ, (crystal δ).Nonempty) ∧
    (¬ ∃ F : Space ≃ Space, IsMotion F ∧ ∀ p, p ∈ crystal false ↔ F p ∈ crystal true) ∧
    (∀ (m : ℕ) [NeZero m], m < 32 → ∀ (K : Kernel m) (R : ℝ),
      Invariant K → Cluster.Symmetric K → Cutoff K R →
      ∀ r t, SectionOK r → SectionOK t → perAtom K false r R = perAtom K true t R) ∧
    (Admissible potential32 radiusSq ∧ Invariant potential32 ∧
      ∀ r t, SectionOK r → SectionOK t →
        perAtom potential32 true t radiusSq < perAtom potential32 false r radiusSq) := by
  refine ⟨nonempty, not_congruent_real,
    fun _ _ hm _ _ hK hs _ _ _ hr ht => tie hK hs (Nat.le_of_lt_succ hm) hr ht _,
    admissible32, metric_invariant potential32_properties.2.1, ?_⟩
  intro r t hr ht
  apply sub_pos.mp
  rw [gap hr ht]
  have h : (0 : ℝ) < (particles false : ℝ) := by exact_mod_cast positive_particles false
  exact div_pos one_pos (mul_pos (by norm_num) h)

end
end PairLab.PhysicalSpace
