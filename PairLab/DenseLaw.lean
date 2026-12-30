module

public import PairLab.OrbitLaw
public import Mathlib.Data.Finset.Preimage

@[expose] public section

/-!
Uniform reduction to a separated periodic configuration. Work with labels
before taking the quotient by translations. The old nonzero support orbits
are matched exactly, leaving only restored clusters meeting a deleted site.
The pressure coefficient is then chosen independently of the candidate.
-/
namespace PairLab.DenseLaw
open Packing Periodize PhysicalLaw Geometry Certificate SmoothAssembly
open scoped Classical
noncomputable section

variable {I Λ E W : Type} [AddCommGroup Λ] [NormedAddCommGroup E]

section Deletion
variable (ρ : ℝ) (C : Cell I Λ E)

abbrev Kept := {i : I // ¬ C.removed ρ i}

def inclusion : Periodize.Site (Kept ρ C) Λ ↪ Periodize.Site I Λ where
  toFun z := (z.1.val, z.2)
  inj' _ _ h := Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

def clean : Cell (Kept ρ C) Λ E where
  site i := C.site i.val
  shift := C.shift
  finite := C.finite
  distinct := C.distinct.comp (inclusion ρ C).injective

theorem clean_y (z : Periodize.Site (Kept ρ C) Λ) :
    (clean ρ C).y z = C.y (inclusion ρ C z) := rfl

theorem clean_subset : Set.range (clean ρ C).y ⊆ Set.range C.y :=
  fun _ ⟨z, hz⟩ => ⟨inclusion ρ C z, hz⟩

theorem clean_mem (y : E) :
    y ∈ Set.range (clean ρ C).y ↔
      y ∈ Set.range C.y ∧ ∀ z ∈ Set.range C.y, z ≠ y → ρ ≤ dist z y := by
  constructor
  · rintro ⟨⟨i,u⟩,rfl⟩
    refine ⟨⟨(i.val,u),rfl⟩, ?_⟩
    rintro _ ⟨z,rfl⟩ hne
    exact le_of_not_gt fun h => i.property ((C.removed_iff ρ i.val u).mpr ⟨z,hne,h⟩)
  · rintro ⟨⟨⟨i,u⟩,rfl⟩,far⟩
    have keep : ¬ C.removed ρ i := by
      intro h
      obtain ⟨z, ne, close⟩ := (C.removed_iff ρ i u).mp h
      exact close.not_ge (far _ ⟨z,rfl⟩ ne)
    exact ⟨(⟨i,keep⟩,u),rfl⟩

theorem clean_separated (x y : Periodize.Site (Kept ρ C) Λ) (hne : x ≠ y) :
    ρ ≤ dist ((clean ρ C).y x) ((clean ρ C).y y) :=
  C.retained_separated (p := inclusion ρ C x) (q := inclusion ρ C y)
    x.1.property ((inclusion ρ C).injective.ne hne)

theorem clean_range_separated {x y : E}
    (hx : x ∈ Set.range (clean ρ C).y) (hy : y ∈ Set.range (clean ρ C).y) (hne : x ≠ y) :
    ρ ≤ dist x y :=
  ((clean_mem ρ C y).mp hy).2 x (clean_subset ρ C hx) hne

def reindex (none : ∀ i, ¬ C.removed ρ i) : Kept ρ C ≃ I where
  toFun := Subtype.val
  invFun i := ⟨i,none i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem clean_eq (none : ∀ i, ¬ C.removed ρ i) :
    Set.range (clean ρ C).y = Set.range C.y := by
  refine Set.Subset.antisymm (clean_subset ρ C) ?_
  rintro _ ⟨⟨i,u⟩,rfl⟩
  exact ⟨((reindex ρ C none).symm i,u),rfl⟩

theorem clean_eq_iff :
    Set.range (clean ρ C).y = Set.range C.y ↔ ∀ i, ¬ C.removed ρ i := by
  refine ⟨?_, clean_eq ρ C⟩
  intro h i hi
  have mem : C.y (i,0) ∈ Set.range (clean ρ C).y := h.symm ▸ Set.mem_range_self _
  obtain ⟨z, ne, close⟩ := (C.removed_iff ρ i 0).mp hi
  exact close.not_ge (((clean_mem ρ C _).mp mem).2 _ (Set.mem_range_self z) ne)

/-- The translation label group is torsion-free whenever a cell contains
at least one root. The empty cell will be treated separately. -/
theorem torsion_free [NormedSpace ℝ E] [Nonempty I] (D : Cell I Λ E) :
    IsAddTorsionFree Λ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have inj : Function.Injective D.shift := by
    intro s t h
    have he : D.y (i,s) = D.y (i,t) := by simp [Cell.y, h]
    exact congrArg Prod.snd (D.distinct he)
  constructor
  intro n hn x y _ he
  apply inj
  have h := congrArg D.shift he
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simpa only [inv_smul_smul₀ hn'] using congrArg (fun v => (n : ℝ)⁻¹ • v) h

def hit (T : Support I Λ) : Prop := ∃ z ∈ T, C.removed ρ z.1

theorem hit_translate (S : Support I Λ) (t : Λ) :
    hit ρ C (translate t S) ↔ hit ρ C S := by
  constructor
  · rintro ⟨y, hy, hd⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨x,hx,hd⟩
  · rintro ⟨x,hx,hd⟩
    exact ⟨shift t x,(mem_translate ..).mpr hx,hd⟩

theorem not_hit_iff (T : Support I Λ) :
    ¬ hit ρ C T ↔ ∃ S : Support (Kept ρ C) Λ, S.map (inclusion ρ C) = T := by
  constructor
  · intro hn
    let e := inclusion ρ C
    refine ⟨T.preimage e e.injective.injOn, ?_⟩
    ext z
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Finset.mem_preimage.mp hx
    · intro hz
      let i : Kept ρ C := ⟨z.1,fun h => hn ⟨z,hz,h⟩⟩
      exact ⟨(i,z.2), Finset.mem_preimage.mpr hz,rfl⟩
  · rintro ⟨S,rfl⟩ ⟨z,hz,bad⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact x.1.property bad

theorem translate_map (S : Support (Kept ρ C) Λ) (t : Λ) :
    translate t (S.map (inclusion ρ C)) = (translate t S).map (inclusion ρ C) := by
  unfold Periodize.translate
  rw [Finset.map_map,Finset.map_map]
  rfl

theorem related_map (S T : Support (Kept ρ C) Λ) :
    Related (S.map (inclusion ρ C)) (T.map (inclusion ρ C)) ↔ Related S T := by
  unfold Related
  exact exists_congr fun t => by rw [translate_map, (Finset.map_injective _).eq_iff]

/-- The coefficient on a retained support is unchanged by adding back
other particles. This is a statement about the unrooted coefficient. -/
theorem interaction_map (F : Family E) (T : Support (Kept ρ C) Λ) :
    interaction F C.y (T.map (inclusion ρ C)) = interaction F (clean ρ C).y T := by
  rw [interaction_eq, interaction_eq, ← coefficient_map]
  exact coefficient_congr fun S _ => (F.restrict_map C.y (inclusion ρ C) S).symm

end Deletion

section Matching
variable (ρ : ℝ) (C : Cell I Λ E) (F : Family E)

theorem interaction_related (tr : F.Translation) {S T : Support I Λ}
    (h : Related S T) : interaction F C.y S = interaction F C.y T := by
  obtain ⟨t,rfl⟩ := h
  have move : C.y ∘ (shift t).toEmbedding = (fun x => x + C.shift t) ∘ C.y :=
    funext (OrbitLaw.site_move C t)
  rw [interaction_eq, interaction_eq, translate, ← coefficient_map]
  apply coefficient_congr
  intro U _
  rw [← F.restrict_map, move]
  exact (tr (C.shift t) U (fun u => C.y u.val)).symm

omit [NormedAddCommGroup E] in
private theorem unique {R : Finset (Support I Λ)} {k : Support I Λ → ℝ}
    (nz : ∀ S ∈ R, k S ≠ 0) (once : ∀ T, k T ≠ 0 → ∃! S, S ∈ R ∧ Related T S)
    {S T : Support I Λ} (hs : S ∈ R) (ht : T ∈ R)
    (he : key S = key T) : S = T :=
  (once S (nz S hs)).unique ⟨hs, key_iff.mp rfl⟩ ⟨ht, key_iff.mp he⟩

/-- Match the two independently chosen representative lists through their
translation keys. The preimage of a retained orbit has exactly one key
on the smaller alphabet. -/
theorem retained_sum (tr : F.Translation)
    (U : Finset (Support I Λ)) (V : Finset (Support (Kept ρ C) Λ))
    (nu : ∀ T ∈ U, interaction F C.y T ≠ 0)
    (ou : ∀ S, interaction F C.y S ≠ 0 → ∃! T, T ∈ U ∧ Related S T)
    (nv : ∀ T ∈ V, interaction F (clean ρ C).y T ≠ 0)
    (ov : ∀ S, interaction F (clean ρ C).y S ≠ 0 → ∃! T, T ∈ V ∧ Related S T) :
    (∑ S ∈ U with ¬ hit ρ C S, interaction F C.y S) =
      ∑ T ∈ V, interaction F (clean ρ C).y T := by
  let kept := U.filter fun S => ¬ hit ρ C S
  let up := fun S : Support (Kept ρ C) Λ => S.map (inclusion ρ C)
  have corr (S : Support (Kept ρ C) Λ) (hs : S ∈ V) :
      ∃ T ∈ kept, key (up S) = key T := by
    have hn : interaction F C.y (up S) ≠ 0 := (interaction_map ρ C F S).trans_ne (nv _ hs)
    obtain ⟨T, ⟨ht, rel⟩, _⟩ := ou _ hn
    have keep : ¬ hit ρ C T := by
      obtain ⟨t,rfl⟩ := rel
      rw [hit_translate]
      exact (not_hit_iff ..).mpr ⟨S,rfl⟩
    exact ⟨T,Finset.mem_filter.mpr ⟨ht,keep⟩,key_iff.mpr rel⟩
  choose! pick hp eq using corr
  symm
  refine Finset.sum_bij (fun S _ => pick S) hp ?_ ?_ ?_
  · intro S hs T ht he
    have hkey : key (up S) = key (up T) := (eq S hs).trans
      ((congrArg key he).trans (eq T ht).symm)
    exact unique nv ov hs ht (key_iff.mpr ((related_map ρ C S T).mp (key_iff.mp hkey)))
  · intro T ht
    obtain ⟨hT, keep⟩ := Finset.mem_filter.mp ht
    obtain ⟨S,rfl⟩ := (not_hit_iff ..).mp keep
    have hn := (interaction_map ρ C F S).symm.trans_ne (nu _ hT)
    obtain ⟨V', ⟨hv, rel⟩, _⟩ := ov S hn
    have hkey : key (up S) = key (up V') := key_iff.mpr ((related_map ..).mpr rel)
    exact ⟨V', hv, unique nu ou (Finset.mem_filter.mp (hp V' hv)).1 hT
      (hkey.trans (eq V' hv)).symm⟩
  · intro S hs
    exact (interaction_map ρ C F S).symm.trans
      (interaction_related C F tr (key_iff.mp (eq S hs)))

theorem diameter {R : ℝ} (hR : 0 ≤ R) (hl : F.Local R)
    {S : Support I Λ} (hn : interaction F C.y S ≠ 0) : C.diameter R S := by
  rw [interaction_eq, F.local_coefficient] at hn
  intro x hx y hy
  by_cases he : x = y
  · rwa [he,dist_self]
  exact le_of_not_gt fun h => hn (F.kernel_range hl (fun z : S => C.y z.val)
    ⟨x,hx⟩ ⟨y,hy⟩ (fun e => he (congrArg Subtype.val e)) h)

end Matching

section Physical
variable [InnerProductSpace ℝ E] {d : Params E} (s : Scheme Space Space W) (w : Coeff)

def fees (d : Params E) (s : Scheme Space Space W) (w : Coeff) (c : ℝ)
    [Fintype I] (C : Cell I Λ E) : ℝ :=
  ∑ i, OrbitLaw.fee (d.law s w c) C.y (i,0) (C.ball d.reach i)

theorem charge (H : d.Sound) (c : ℝ) [Fintype I] (C : Cell I Λ E) :
    fees d s w c C = fees d s w 0 C + c * C.pressure d.ρ (window d.ρ) 104 := by
  rw [fees, fees, OrbitLaw.charge_cell s w c H, OrbitLaw.charge_cell s w 0 H, zero_mul, add_zero]
  rfl

/-- The difference in unpenalized energies is the ordinary, unordered
kernel sum over precisely the nonzero restored orbits. In particular
the two representative choices need not have compatible anchors. -/
theorem restored (H : d.Sound) (ord : Verified.Order105 s w)
    [Fintype I] [IsAddTorsionFree Λ] (C : Cell I Λ E) :
    ∃ S : Finset (Support I Λ),
      (∀ T ∈ S, T.card ≤ 105 ∧ C.diameter (2*d.reach) T ∧ hit d.ρ C T) ∧
      (∀ T ∈ S, ∀ U ∈ S, ∀ t, Cell.translate T t = U → T = U) ∧
      (∀ T, interaction (d.law s w 0).family C.y T ≠ 0 → hit d.ρ C T →
        ∃! U, U ∈ S ∧ Related T U) ∧
      fees d s w 0 C = fees d s w 0 (clean d.ρ C) +
        ∑ T ∈ S, interaction (d.law s w 0).family C.y T := by
  let F := (d.law s w 0).family
  obtain ⟨U, _, nu, ou, su⟩ := OrbitLaw.physical s w 0 H ord C
  obtain ⟨V, _, nv, ov, sv⟩ := OrbitLaw.physical s w 0 H ord (clean d.ρ C)
  have old : (∑ T ∈ U with ¬ hit d.ρ C T, interaction F C.y T) =
      fees d s w 0 (clean d.ρ C) :=
    (retained_sum d.ρ C F (d.translation s w 0) U V (fun _ h => (nu _ h).2.2) ou
      (fun _ h => (nv _ h).2.2) ov).trans sv
  let S := U.filter (hit d.ρ C)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro T ht
    obtain ⟨hu, hh⟩ := Finset.mem_filter.mp ht
    exact ⟨(nu T hu).2.1, diameter C F (mul_nonneg (by norm_num) (Params.reach_nonneg H))
      (Params.local_energy s w 0 H) (nu T hu).2.2, hh⟩
  · intro T ht Y hy t he
    rw [OrbitLaw.translate_eq] at he
    exact unique (fun _ h => (nu _ h).2.2) ou (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp hy).1 (key_iff.mpr ⟨t, he⟩)
  · intro T hn hh
    obtain ⟨Y, ⟨hy, rel⟩, hu⟩ := ou T hn
    have hitY : hit d.ρ C Y := by
      obtain ⟨t, rfl⟩ := rel
      exact (hit_translate ..).mpr hh
    exact ⟨Y, ⟨Finset.mem_filter.mpr ⟨hy,hitY⟩,rel⟩,
      fun Z hz => hu Z ⟨(Finset.mem_filter.mp hz.1).1,hz.2⟩⟩
  · have eq := Finset.sum_filter_add_sum_filter_not U (hit d.ρ C) (interaction F C.y)
    rw [old, su, add_comm] at eq
    exact eq.symm

/-- The bound belongs to the zero-pressure law. Consequently the choice
of the pressure coefficient below is not circular. -/
theorem bound (H : d.Sound) (ord : Verified.Order105 s w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) x, |(d.law s w 0).family.arity n x| ≤ K := by
  let : FiniteDimensional ℝ E := Module.Finite.of_basis d.basis
  let F := d.law s w 0
  exact F.family.uniform_bound (fun _ _ x => F.order x ord)
    (F.total_smooth (d.regular s w 0)) (d.translation s w 0) (Params.local_energy s w 0 H)

theorem fees_empty (d : Params E) (c : ℝ) [Fintype I] [IsEmpty I] (C : Cell I Λ E) :
    fees d s w c C = 0 := by simp [fees]

/-- A single coefficient works for every choice of periods and motif,
including the empty retained cell. Every deleted orbit contributes at
least one unit of strict surplus to the estimate. -/
theorem uniform (H : d.Sound) (ord : Verified.Order105 s w) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I Λ : Type) [Fintype I] [AddCommGroup Λ] (C : Cell I Λ E),
      fees d s w 0 (clean d.ρ C) + (Fintype.card (C.Deleted d.ρ) : ℝ) ≤ fees d s w c C := by
  let : FiniteDimensional ℝ E := Module.Finite.of_basis d.basis
  obtain ⟨K, hk, boundK⟩ := bound s w H ord
  obtain ⟨c,hc,price⟩ := Packing.uniform E (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (Params.reach_nonneg H)) H.rho hk 104 (by decide) Unit
  refine ⟨c, hc, ?_⟩
  intro I Λ _ _ C
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [fees_empty, fees_empty]
    simp
  | inr h =>
    let : IsAddTorsionFree Λ := torsion_free C
    obtain ⟨S, small, once, _, eq⟩ := restored s w H ord C
    let cost (t : S) := interaction (d.law s w 0).family C.y t.val
    have lower (t : S) : -K ≤ cost t := (abs_le.mp (boundK _ _)).1
    have le := price I Λ S C (fun _ => ()) Subtype.val (fun t => (small _ t.property).1)
      (fun t => (small _ t.property).2.1) (fun t => (small _ t.property).2.2)
      (fun t u v _ he => Subtype.ext (once _ t.property _ u.property v he))
      cost lower (fees d s w 0 (clean d.ρ C))
    rw [charge s w H c C, eq, ← Finset.sum_coe_sort S]
    exact le

/-- Add one unit per actual particle in the period cell. -/
def augmented (d : Params E) (s : Scheme Space Space W) (w : Coeff) (c : ℝ)
    [Fintype I] (C : Cell I Λ E) : ℝ := (Fintype.card I : ℝ) + fees d s w c C

def Controls (d : Params E) (s : Scheme Space Space W) (w : Coeff) (c : ℝ) : Prop :=
  ∀ (I Λ : Type) [Fintype I] [AddCommGroup Λ] (C : Cell I Λ E),
    fees d s w 0 (clean d.ρ C) + (Fintype.card (C.Deleted d.ρ) : ℝ) ≤ fees d s w c C

theorem controls (H : d.Sound) (ord : Verified.Order105 s w) :
    ∃ c : ℝ, 0 < c ∧ Controls d s w c := uniform s w H ord

variable [Fintype I]

omit [InnerProductSpace ℝ E] in
theorem split_card (ρ : ℝ) (C : Cell I Λ E) :
    Fintype.card (Kept ρ C) + Fintype.card (C.Deleted ρ) = Fintype.card I := by
  rw [add_comm, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (C.removed ρ))

omit [InnerProductSpace ℝ E] in
theorem no_deletion (ρ : ℝ) (C : Cell I Λ E) :
    Fintype.card (C.Deleted ρ) = 0 ↔ ∀ i, ¬ C.removed ρ i := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun h i hi => h.false ⟨i,hi⟩, fun h => ⟨fun i => h i.val i.property⟩⟩

theorem augmented_empty (d : Params E) (c : ℝ) [IsEmpty I] (C : Cell I Λ E) :
    augmented d s w c C = 0 := by simp [augmented, fees_empty]

theorem unchanged (H : d.Sound) (ord : Verified.Order105 s w) (C : Cell I Λ E)
    (none : ∀ i, ¬ C.removed d.ρ i) :
    fees d s w 0 (clean d.ρ C) = fees d s w 0 C := by
  cases isEmpty_or_nonempty I with
  | inl h => rw [fees_empty, fees_empty]
  | inr h =>
    let : IsAddTorsionFree Λ := torsion_free C
    obtain ⟨S, small, _, _, eq⟩ := restored s w H ord C
    have empty : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨z, _, bad⟩ := (small T ht).2.2
      exact none _ bad
    rw [empty, Finset.sum_empty, add_zero] at eq
    exact eq.symm

theorem augmented_unchanged (H : d.Sound) (ord : Verified.Order105 s w) (C : Cell I Λ E)
    (none : ∀ i, ¬ C.removed d.ρ i) :
    augmented d s w 0 (clean d.ρ C) = augmented d s w 0 C := by
  rw [augmented, augmented, unchanged s w H ord C none,
    Fintype.card_congr (reindex d.ρ C none)]

theorem pressure_off (H : d.Sound) (C : Cell I Λ E)
    (far : ∀ z y, z ≠ y → 2 * d.ρ ≤ dist (C.y z) (C.y y)) (c : ℝ) :
    augmented d s w c C = augmented d s w 0 C := by
  rw [augmented, augmented, charge s w H c C, C.pressure_zero H.rho 104 (by decide) far,
    mul_zero, add_zero]

variable {s w} {c : ℝ}

theorem Controls.augmented_bound (h : Controls d s w c) (C : Cell I Λ E) :
    augmented d s w 0 (clean d.ρ C) + 2 * (Fintype.card (C.Deleted d.ρ) : ℝ) ≤
      augmented d s w c C := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (split_card d.ρ C)
  simp only [Nat.cast_add] at hc
  unfold augmented
  linarith only [hc, h I Λ C]

theorem Controls.strict (h : Controls d s w c) (C : Cell I Λ E)
    (deleted : ∃ i, C.removed d.ρ i) :
    fees d s w 0 (clean d.ρ C) < fees d s w c C := by
  obtain ⟨i, hi⟩ := deleted
  have hp : (0 : ℝ) < Fintype.card (C.Deleted d.ρ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩)
  exact (lt_add_of_pos_right _ hp).trans_le (h I Λ C)

/-- Zero energy leaves no deleted particles. This direction needs no
assumption on the pressure of the retained configuration. -/
theorem Controls.equality (h : Controls d s w c) (C : Cell I Λ E)
    (nonneg : 0 ≤ augmented d s w 0 (clean d.ρ C)) (zero : augmented d s w c C = 0) :
    (∀ i, ¬ C.removed d.ρ i) ∧ Set.range (clean d.ρ C).y = Set.range C.y ∧
      augmented d s w 0 (clean d.ρ C) = 0 := by
  have le := h.augmented_bound C
  have pos : (0 : ℝ) ≤ Fintype.card (C.Deleted d.ρ) := Nat.cast_nonneg _
  have card : (Fintype.card (C.Deleted d.ρ) : ℝ) = 0 := by linarith only [nonneg, zero, le, pos]
  have none := (no_deletion d.ρ C).mp (Nat.cast_eq_zero.mp card)
  exact ⟨none, clean_eq _ C none, by linarith only [le, pos, nonneg, zero]⟩

/-- Reduction of an arbitrary nonempty competitor to the separated case.
The hypothesis about the separated case is never applied to an empty cell. -/
theorem Controls.select (h : Controls d s w c) [Nonempty I] (C : Cell I Λ E)
    (target : Set (Set E))
    (sparse : ∀ (K : Type) [Fintype K] [Nonempty K] (Y : Cell K Λ E),
      (∀ x ∈ Set.range Y.y, ∀ y ∈ Set.range Y.y, x ≠ y → d.ρ ≤ dist x y) →
      0 ≤ augmented d s w 0 Y ∧
        (augmented d s w 0 Y = 0 → Set.range Y.y ∈ target)) :
    0 ≤ augmented d s w c C ∧
      (augmented d s w c C = 0 → Set.range C.y ∈ target) := by
  have le := h.augmented_bound C
  have pos : (0 : ℝ) ≤ Fintype.card (C.Deleted d.ρ) := Nat.cast_nonneg _
  cases isEmpty_or_nonempty (Kept d.ρ C) with
  | inl empty =>
    obtain ⟨i⟩ := ‹Nonempty I›
    have gone : C.removed d.ρ i := by_contra fun keep => empty.false ⟨i,keep⟩
    have hp : (0 : ℝ) < Fintype.card (C.Deleted d.ρ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨i,gone⟩⟩)
    rw [augmented_empty] at le
    have strict : 0 < augmented d s w c C := by linarith only [hp, le]
    exact ⟨strict.le, fun hz => (strict.ne' hz).elim⟩
  | inr nonempty =>
    obtain ⟨lo, goal⟩ := sparse _ (clean d.ρ C) (fun _ hx _ hy => clean_range_separated _ C hx hy)
    refine ⟨by linarith only [lo, le, pos], fun zero => ?_⟩
    obtain ⟨_, eq, hz⟩ := h.equality C lo zero
    rw [← eq]
    exact goal hz

end Physical

end
end PairLab.DenseLaw
