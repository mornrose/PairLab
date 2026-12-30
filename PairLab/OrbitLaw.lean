module

public import PairLab.Periodize
public import PairLab.PhysicalLaw
public import PairLab.Packing

@[expose] public section

/-! An actual rooted decomposition of EnergyLaw. Every ordered frame
belongs to its first vertex. The ambient label type may be infinite
even though the table and each local neighborhood are finite. -/

namespace PairLab.OrbitLaw
open Periodize
open scoped Classical
noncomputable section

variable {P I J B E : Type} (D : EnergyLaw.Law E I J B)

abbrev Frame (P : Type) := Fin 5 ↪ P

def inclusion (S : Finset P) : Frame S ↪ Frame P where
  toFun a := a.trans (Function.Embedding.subtype (fun i => i ∈ S))
  inj' := by
    intro a b he
    exact Function.Embedding.ext fun i => Subtype.ext (DFunLike.congr_fun he i)

def frames (S : Finset P) := Finset.univ.map (inclusion S)

def headed (z : P) (S : Finset P) := (frames S).filter fun a => a 0 = z

theorem mem_frames {a : Frame P} {S : Finset P} :
    a ∈ frames S ↔ ∀ i, a i ∈ S := by
  constructor
  · intro h
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h
    exact fun i => (b i).property
  · intro h
    let b : Frame S := ⟨fun i => ⟨a i, h i⟩, fun _ _ e => a.injective (congrArg Subtype.val e)⟩
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

theorem mem_headed {z : P} {a : Frame P} {S : Finset P} :
    a ∈ headed z S ↔ (∀ i, a i ∈ S) ∧ a 0 = z := by
  rw [headed, Finset.mem_filter, mem_frames]

def fee (x : P → E) (z : P) (S : Finset P) :=
  (∑ a ∈ headed z S, D.localPrice x (x ∘ a) S) + D.pressure * D.localCrowd x z S

/-- Insertion defines the same formula when the queried root was absent.
It changes no term actually used in the finite energy. -/
def e (x : P → E) (z : P) (S : Finset P) := fee D x z (insert z S)

theorem e_eq (x : P → E) (z : P) {S : Finset P} (hz : z ∈ S) :
    e D x z S = fee D x z S := by rw [e, Finset.insert_eq_of_mem hz]

theorem price_subtype (x : P → E) (u : EnergyLaw.Frame E) (S : Finset P) :
    D.localPrice x u S = D.localPrice (fun i : S => x i.val) u Finset.univ := by
  unfold EnergyLaw.Law.localPrice
  congr 1
  · funext j
    exact (Finset.sum_coe_sort S (fun i => D.weight u (x i) j)).symm
  · exact congrArg (D.fixed u + ·) (Finset.sum_coe_sort S fun i => D.error u (x i)).symm

theorem formula (x : P → E) (S : Finset P) :
    D.family.restrict x S =
      (∑ a ∈ frames S, D.localPrice x (x ∘ a) S) + D.pressure * ∑ i ∈ S, D.localCrowd x i S := by
  change D.value S (fun i => x i.val) = _
  rw [EnergyLaw.Law.value, frames, Finset.sum_map, ← Finset.sum_coe_sort S (fun i => D.localCrowd x i S)]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    let u : EnergyLaw.Frame E := x ∘ (inclusion S a)
    change D.localPrice (fun i : S => x i.val) u Finset.univ = D.localPrice x u S
    unfold EnergyLaw.Law.localPrice
    congr 1
    · funext j
      exact Finset.sum_coe_sort S (fun i => D.weight u (x i) j)
    · exact congrArg (D.fixed u + ·) (Finset.sum_coe_sort S fun i => D.error u (x i))
  · apply congrArg (D.pressure * ·)
    apply Finset.sum_congr rfl
    intro i _
    unfold EnergyLaw.Law.localCrowd
    rw [← Finset.sum_coe_sort S (fun p => if p = i.val then 0 else D.near (x i.val) (x p))]
    simp only [Subtype.ext_iff]

theorem decomp (x : P → E) (S : Finset P) :
    D.family.restrict x S = ∑ z ∈ S, e D x z S := by
  have maps : ∀ a ∈ frames S, a 0 ∈ S := fun _ ha => mem_frames.mp ha 0
  have root := Finset.sum_fiberwise_of_maps_to (g := fun a : Frame P => a 0)
    maps (fun a => D.localPrice x (x ∘ a) S)
  rw [formula, ← root, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z hz => (e_eq D x z hz).symm

def relabel (σ : P ≃ P) : Frame P ≃ Frame P :=
  Equiv.embeddingCongr (Equiv.refl _) σ

private theorem relabel_eq (σ : P ≃ P) (a : Frame P) (i : Fin 5) :
    relabel σ a i = σ (a i) := rfl

theorem headed_map (σ : P ≃ P) (z : P) (S : Finset P) :
    headed (σ z) (S.map σ.toEmbedding) = (headed z S).map (relabel σ).toEmbedding := by
  ext a
  obtain ⟨b, rfl⟩ := (relabel σ).surjective a
  rw [mem_headed, Finset.mem_map]
  simp [relabel_eq, mem_headed]

theorem relabel_fee (x : P → E) (σ : P ≃ P) {g : E → E} (pres : D.Preserves g)
    (move : ∀ i, x (σ i) = g (x i)) (z : P) (S : Finset P) :
    fee D x (σ z) (S.map σ.toEmbedding) = fee D x z S := by
  rw [fee, fee, headed_map, Finset.sum_map]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    have pos : x ∘ relabel σ a = g ∘ (x ∘ a) := funext fun i => move (a i)
    simp only [Equiv.coe_toEmbedding, pos, EnergyLaw.Law.localPrice, EnergyLaw.Law.cost,
      Finset.sum_map, move, pres.gate, pres.weight, pres.fixed, pres.error]
  · simp only [EnergyLaw.Law.localCrowd, Finset.sum_map, Equiv.coe_toEmbedding,
      σ.injective.eq_iff, move, pres.near]

theorem relabel_e (x : P → E) (σ : P ≃ P) {g : E → E} (pres : D.Preserves g)
    (move : ∀ i, x (σ i) = g (x i)) (z : P) (S : Finset P) :
    e D x (σ z) (S.map σ.toEmbedding) = e D x z S := by
  simpa only [e, Finset.map_insert, Equiv.coe_toEmbedding] using
    relabel_fee D x σ pres move z (insert z S)

variable {K Λ : Type} [AddCommGroup Λ]

theorem cov [AddCommGroup E] (x : Periodize.Site K Λ → E) (T : Λ → E)
    (move : ∀ t z, x (shift t z) = x z + T t)
    (pres : ∀ t : E, D.Preserves (fun y => y + t)) :
    Covariant (e D x) := by
  intro t z S
  exact relabel_e D x (shift t) (pres (T t)) (move t) z S

variable [NormedAddCommGroup E] {R : ℝ}

/-- The raw radius for the rooted energy. The diameter bound for the
resulting unrooted kernel can be twice this radius. -/
structure Radius (R : ℝ) : Prop where
  frame : ∀ u, D.gate u ≠ 0 → ∀ i, dist (u i) (u 0) ≤ R
  outside : ∀ u, D.gate u ≠ 0 → ∀ y, R < dist y (u 0) →
    (∀ i, D.weight u y i = 0) ∧ D.error u y = 0
  near : ∀ y z, R < dist z y → D.near y z = 0

omit [NormedAddCommGroup E] in
private theorem zero_price (x : P → E) (u : EnergyLaw.Frame E)
    (zero : D.gate u = 0) (S : Finset P) : D.localPrice x u S = 0 := by
  rw [EnergyLaw.Law.localPrice, EnergyLaw.Law.cost, Certificate.price, Penalty.frame_eval,
    zero, zero_mul]

theorem fee_restrict (radius : Radius D R) (x : P → E) (z : P) {T S : Finset P}
    (sub : T ⊆ S) (cover : ∀ p ∈ S, dist (x p) (x z) ≤ R → p ∈ T) :
    fee D x z S = fee D x z T := by
  have far (p : P) (hp : p ∈ S) (miss : p ∉ T) : R < dist (x p) (x z) :=
    lt_of_not_ge fun le => miss (cover p hp le)
  have smaller : headed z T ⊆ headed z S := by
    intro a ha
    obtain ⟨ha, hz⟩ := mem_headed.mp ha
    exact mem_headed.mpr ⟨fun i => sub (ha i), hz⟩
  unfold fee
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_subset smaller]
    · apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨_, hz⟩ := mem_headed.mp ha
      by_cases zero : D.gate (x ∘ a) = 0
      · rw [zero_price D x _ zero, zero_price D x _ zero]
      have van (p : P) (hp : p ∈ S) (miss : p ∉ T) :=
        radius.outside (x ∘ a) zero (x p) (by
          rw [Function.comp_apply, hz]
          exact far p hp miss)
      unfold EnergyLaw.Law.localPrice
      congr 1
      · funext i
        exact (Finset.sum_subset sub fun p hp hn => (van p hp hn).1 i).symm
      · exact congrArg (D.fixed (x ∘ a) + ·)
          (Finset.sum_subset sub fun p hp hn => (van p hp hn).2).symm
    · intro a ha miss
      obtain ⟨ha, hz⟩ := mem_headed.mp ha
      apply zero_price
      by_contra nz
      apply miss
      refine mem_headed.mpr ⟨fun i => cover _ (ha i) ?_, hz⟩
      simpa only [Function.comp_apply, hz] using radius.frame (x ∘ a) nz i
  · apply congrArg (D.pressure * ·)
    unfold EnergyLaw.Law.localCrowd
    apply congrArg (· ^ 104)
    symm
    apply Finset.sum_subset sub
    intro p hp hn
    simp only [radius.near (x z) (x p) (far p hp hn), ite_self]

theorem e_restrict (radius : Radius D R) (x : P → E) (z : P) (N : Finset P)
    (cover : ∀ p, dist (x p) (x z) ≤ R → p ∈ N) (S : Finset P) :
    e D x z S = e D x z (S ∩ N) := by
  apply fee_restrict D radius x z
  · exact Finset.insert_subset_insert _ Finset.inter_subset_left
  · intro p hp le
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hp, cover p le⟩)

theorem loc (radius : Radius D R) (x : Periodize.Site K Λ → E) (N : K → Support K Λ)
    (cover : ∀ i p, dist (x p) (x (i,0)) ≤ R → p ∈ N i) : Local (e D x) N :=
  fun i S => e_restrict D radius x (i,0) (N i) (cover i) S

def balls (x : Periodize.Site K Λ → E) (R : ℝ)
    (fin : ∀ i : K, {p | dist (x p) (x (i,0)) ≤ R}.Finite) (i : K) :
    Support K Λ := (fin i).toFinset

theorem mem_balls (x : Periodize.Site K Λ → E)
    (fin : ∀ i : K, {p | dist (x p) (x (i,0)) ≤ R}.Finite) (i : K) (p : Periodize.Site K Λ) :
    p ∈ balls x R fin i ↔ dist (x p) (x (i,0)) ≤ R :=
  Set.Finite.mem_toFinset _

theorem root_mem (x : Periodize.Site K Λ → E)
    (fin : ∀ i : K, {p | dist (x p) (x (i,0)) ≤ R}.Finite) (hR : 0 ≤ R) (i : K) :
    (i,0) ∈ balls x R fin i := (mem_balls x fin i _).mpr (by rw [dist_self]; exact hR)

variable [Fintype K] [IsAddTorsionFree Λ]

/-- Only finitely many nonzero translation orbits occur. Their sum counts
each unordered cluster once and equals the frame and crowding fees in one
cell, with a separate local observation ball for each cell root. -/
def Exact (x : Periodize.Site K Λ → E) (N : K → Support K Λ) : Prop :=
  ∃ C ⊆ candidates N,
    (∀ T ∈ C, 2 ≤ T.card ∧ T.card ≤ 105 ∧ interaction D.family x T ≠ 0) ∧
    (∀ S, interaction D.family x S ≠ 0 → ∃! T, T ∈ C ∧ Related S T) ∧
    (∑ T ∈ C, interaction D.family x T) = ∑ i, fee D x (i,0) (N i)

theorem exact_of_cover (order : D.family.HasOrder) (pres : ∀ t : E, D.Preserves (fun y => y + t))
    (hR : 0 ≤ R) (radius : Radius D R) (x : Periodize.Site K Λ → E) (T : Λ → E)
    (move : ∀ t z, x (shift t z) = x z + T t) (N : K → Support K Λ)
    (cover : ∀ i p, dist (x p) (x (i,0)) ≤ R → p ∈ N i) :
    Exact D x N := by
  obtain ⟨C, sub, nz, once, eq⟩ := kernel_periodization D.family x order (decomp D x)
    (cov D x T move pres) (loc D radius x N cover)
  refine ⟨C, sub, nz, once, eq.trans (Finset.sum_congr rfl ?_)⟩
  intro i _
  exact e_eq D x _ (cover i _ (by rw [dist_self]; exact hR))

theorem periodization (order : D.family.HasOrder)
    (pres : ∀ t : E, D.Preserves (fun y => y + t))
    (hR : 0 ≤ R) (radius : Radius D R) (x : Periodize.Site K Λ → E) (T : Λ → E)
    (move : ∀ t z, x (shift t z) = x z + T t)
    (fin : ∀ i : K, {p | dist (x p) (x (i,0)) ≤ R}.Finite) :
    Exact D x (balls x R fin) :=
  exact_of_cover D order pres hR radius x T move _ fun i p => (mem_balls x fin i p).mpr

omit [Fintype K] [IsAddTorsionFree Λ] [NormedAddCommGroup E] in
theorem translate_eq (S : Support K Λ) (t : Λ) :
    Packing.Cell.translate S t = translate t S := by
  rw [Packing.Cell.translate, translate, Finset.map_eq_image]
  rfl

omit [Fintype K] [IsAddTorsionFree Λ] in
theorem site_move (C : Packing.Cell K Λ E) (t : Λ) (z : Periodize.Site K Λ) :
    C.y (shift t z) = C.y z + C.shift t := by
  simp only [Packing.Cell.y, shift_apply, map_add, add_assoc]

theorem packed (order : D.family.HasOrder) (pres : ∀ t : E, D.Preserves (fun y => y + t))
    (hR : 0 ≤ R) (radius : Radius D R) (C : Packing.Cell K Λ E) :
    Exact D C.y (C.ball R) := by
  apply exact_of_cover D order pres hR radius C.y C.shift (site_move C)
  intro i p h
  rw [C.mem_ball]
  simpa only [Packing.Cell.disp, Packing.Cell.y, dist_eq_norm, map_zero, add_zero] using h

section Physical

open PhysicalLaw Geometry Certificate FlatWindows
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : Params V} (s : Scheme Space Space B) (w : Coeff) (c : ℝ)

theorem physical_radius (H : d.Sound) : Radius (d.law s w c) d.reach := by
  refine ⟨fun _ h => Params.vertex H h, fun _ h => Params.vanishing H h, ?_⟩
  intro y z far
  change d.repel y z = 0
  have hr : 2 * d.ρ ≤ d.reach := (le_max_left _ _).trans (le_max_right _ _)
  exact FlatWindows.vanishes H.rho.le (by linarith [H.rho])
    (by rw [dist_comm]; exact hr.trans far.le)

theorem physical_preserves (d : Params V) (t : V) :
    (d.law s w c).Preserves (fun y => y + t) := by
  simpa only [show ∀ y : V, (LinearIsometryEquiv.refl ℝ V) y = y from fun _ => rfl,
    add_comm t] using d.covariant s w c (LinearIsometryEquiv.refl ℝ V) t

omit [IsAddTorsionFree Λ] [Fintype K] in
theorem charge_weight (d : Params V) (C : Packing.Cell K Λ V) (i : K) (z : K × Λ) :
    d.repel (C.y (i,0)) (C.y z) = C.weight (Packing.window d.ρ) i z := by
  have root : C.y (i,0) = C.site i := by simp [Packing.Cell.y]
  rw [root, Params.repel, dist_comm, dist_eq_norm, Packing.Cell.weight, Packing.Cell.disp,
    Packing.window, cutoff]
  have h : (2 * d.ρ) ^ 2 = 4 * d.ρ ^ 2 := by ring
  rw [h, show 4 * d.ρ ^ 2 - d.ρ ^ 2 = 3 * d.ρ ^ 2 by ring]

omit [IsAddTorsionFree Λ] in
theorem charge_near (H : d.Sound) (C : Packing.Cell K Λ V) (i : K) :
    (d.law s w c).localCrowd C.y (i,0) (C.ball d.reach i) =
      C.mass d.ρ (Packing.window d.ρ) i ^ 104 := by
  unfold EnergyLaw.Law.localCrowd Packing.Cell.mass
  apply congrArg (· ^ 104)
  have sub : C.near d.ρ i ⊆ C.ball d.reach i := by
    intro z hz
    rw [C.mem_ball]
    exact ((C.mem_ball _ i z).mp (Finset.mem_of_mem_erase hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  rw [Finset.sum_coe_sort, ← Finset.sum_subset sub]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [ite_eq_right (Finset.mem_erase.mp hz).1]
    exact charge_weight d C i z
  · intro z _ hz
    split
    · rfl
    · next ne =>
      change d.repel (C.y (i,0)) (C.y z) = 0
      rw [charge_weight]
      exact not_not.mp (fun hn => hz (C.support H.rho ne hn))

omit [IsAddTorsionFree Λ] in
theorem charge_cell (H : d.Sound) (C : Packing.Cell K Λ V) :
    (∑ i, fee (d.law s w c) C.y (i,0) (C.ball d.reach i)) =
      (∑ i, ∑ a ∈ headed (i,0) (C.ball d.reach i),
        (d.law s w c).localPrice C.y (C.y ∘ a) (C.ball d.reach i)) +
        c * C.pressure d.ρ (Packing.window d.ρ) 104 := by
  simp only [fee, Finset.sum_add_distrib, charge_near s w c H C, ← Finset.mul_sum]
  rfl

/-- The concrete physical law uses exactly the finite-table kernels of
SmoothAssembly. The labels of the periodic set need not form a finite
type. Only the number of roots per cell is finite. -/
theorem physical (H : d.Sound) (order : Verified.Order105 s w) (C : Packing.Cell K Λ V) :
    Exact (d.law s w c) C.y (C.ball d.reach) :=
  packed (d.law s w c) (fun _ _ x => (d.law s w c).order x order)
    (physical_preserves s w c d) (Params.reach_nonneg H) (physical_radius s w c H) C

end Physical

end
end PairLab.OrbitLaw
