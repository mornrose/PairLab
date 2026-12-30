module
public import PairLab.Separation

@[expose] public section

/-! Quotient by the *full* period group. A single unordered orbit under
the full period group contains exactly |H| times n! ordered cell listings,
where H is the subgroup of additional periods modulo the chosen cell. -/
namespace PairLab.Primitive
open Geometry Physical Cluster
open scoped Classical
noncomputable section

def Period (δ : Bool) (t : Lattice) : Prop := ∀ u, pattern δ (u + t) = pattern δ u

theorem period_residue {δ : Bool} {s t : Lattice} (h : CRT.reducePoint t = CRT.reducePoint s)
    (hs : Period δ s) : Period δ t := by
  intro u
  exact (pattern_periodic δ (u+t) (u+s) (by rw [red_add, red_add, h])).trans (hs u)

theorem period_zero (δ : Bool) : Period δ 0 := by intro u; rw [add_zero]
theorem Period.neg {δ : Bool} {t : Lattice} (h : Period δ t) : Period δ (-t) := by
  intro u
  simpa using (h (u + -t)).symm
theorem Period.add {δ : Bool} {s t : Lattice} (h : Period δ s) (g : Period δ t) :
    Period δ (s+t) := by
  intro u
  rw [← add_assoc, g, h]

def shifts (δ : Bool) : Finset CRT.Cell :=
  Finset.univ.filter fun c => ∃ t, Period δ t ∧ CRT.reducePoint t = c

theorem shifts_iff (δ : Bool) (c : CRT.Cell) :
    c ∈ shifts δ ↔ ∃ t, Period δ t ∧ CRT.reducePoint t = c := by
  simp only [shifts, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem pos_image {A B : Type} [Fintype B] (f : A → B) (P : A → Prop)
    (a : A) (h : P a) :
    0 < (Finset.univ.filter (fun b => ∃ t, P t ∧ f t = b)).card :=
  Finset.card_pos.mpr ⟨f a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h,rfl⟩⟩

theorem shifts_pos (δ : Bool) : 0 < (shifts δ).card :=
  pos_image CRT.reducePoint (Period δ) 0 (period_zero δ)

variable {n : ℕ}

def relates (δ : Bool) (x y : Positions n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (t : Lattice), Period δ t ∧ y = move (x ∘ σ) t

theorem real_support {δ : Bool} {x y : Positions n} (hy : Function.Injective y) :
    relates δ x y ↔ ∃ t, Period δ t ∧ ∀ p, p ∈ Set.range x ↔ p + t ∈ Set.range y := by
  constructor
  · rintro ⟨σ,t,h,rfl⟩
    refine ⟨t,h,fun p => ⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i, by simp [move]⟩
    · rintro ⟨i,he⟩
      exact ⟨σ i, add_right_cancel he⟩
  · rintro ⟨t,ht,h⟩
    have pre (i : Fin n) : ∃ j, x j + t = y i := by
      have hx : y i - t ∈ Set.range x := (h _).mpr ⟨i, (sub_add_cancel _ _).symm⟩
      obtain ⟨j,hj⟩ := hx
      exact ⟨j, by rw [hj, sub_add_cancel]⟩
    choose f hf using pre
    have fi : Function.Injective f := by
      intro i j hij
      apply hy
      rw [← hf i, ← hf j, hij]
    exact ⟨Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩, t, ht, funext fun i => (hf i).symm⟩

variable {δ : Bool} {x y z : Positions n}

theorem relates.refl (δ : Bool) (x : Positions n) : relates δ x x :=
  ⟨1, 0, period_zero _, funext fun i => (add_zero (x i)).symm⟩

theorem relates.symm (h : relates δ x y) : relates δ y x := by
  obtain ⟨σ,t,ht,rfl⟩ := h
  exact ⟨σ.symm,-t,ht.neg,by funext i; simp [move]⟩

theorem relates.trans (h : relates δ x y) (g : relates δ y z) : relates δ x z := by
  obtain ⟨σ,t,ht,rfl⟩ := h
  obtain ⟨τ,s,hs,rfl⟩ := g
  exact ⟨τ.trans σ,t+s,ht.add hs,by funext i; simp [move,add_assoc]⟩

def block (δ : Bool) (S : Finset (Positions n)) (x : Positions n) :=
  S.filter (relates δ x)

def chooseRep (δ : Bool) (S : Finset (Positions n)) (x : Positions n) :=
  Unordered.pick (block δ S x)

def base (δ : Bool) (S : Finset (Positions n)) := S.image (chooseRep δ S)

theorem choose_spec {S : Finset (Positions n)} (δ : Bool) (hx : x ∈ S) :
    chooseRep δ S x ∈ S ∧ relates δ x (chooseRep δ S x) := by
  have hn : (block δ S x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,.refl _ _⟩⟩
  apply Finset.mem_filter.mp
  unfold chooseRep Unordered.pick
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem choose_eq (S : Finset (Positions n)) (h : relates δ x y) :
    chooseRep δ S x = chooseRep δ S y := by
  apply congrArg Unordered.pick
  ext z
  simp only [block, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

theorem choose_id {S : Finset (Positions n)} (hx : x ∈ base δ S) :
    x ∈ S ∧ chooseRep δ S x = x := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(choose_spec δ hy).1, (choose_eq S (choose_spec δ hy).2).symm⟩

theorem unique_rep {S : Finset (Positions n)} (δ : Bool) (hx : x ∈ S) :
    ∃! y, y ∈ base δ S ∧ relates δ x y := by
  refine ⟨chooseRep δ S x, ⟨Finset.mem_image_of_mem _ hx, (choose_spec δ hx).2⟩, ?_⟩
  exact fun y hy => (choose_id hy.1).2.symm.trans (choose_eq S hy.2).symm

theorem sum_blocks (δ : Bool) (S : Finset (Positions n)) (f : Positions n → ℝ) :
    (∑ x ∈ S, f x) = ∑ x ∈ base δ S, ∑ y ∈ block δ S x, f y := by
  have maps : ∀ x ∈ S, chooseRep δ S x ∈ base δ S :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to maps f]
  apply Finset.sum_congr rfl
  intro x hx
  suffices S.filter (fun y => chooseRep δ S y = x) = block δ S x by rw [this]
  ext y
  simp only [block, Finset.mem_filter]
  refine and_congr_right fun hy => ⟨?_, fun h => (choose_eq S h).symm.trans (choose_id hx).2⟩
  intro he
  rw [← he]
  exact (choose_spec δ hy).2.symm

variable [NeZero n] {r : Reps} {R : ℝ}

def delta (r : Reps) (x : Positions n) (σ : Equiv.Perm (Fin n)) (c : CRT.Cell) :=
  r (CRT.reducePoint (x (σ 0)) + c) - x (σ 0)

theorem red_delta (hr : SectionOK r) (x : Positions n) (σ : Equiv.Perm (Fin n)) (c : CRT.Cell) :
    CRT.reducePoint (delta r x σ c) = c := by
  rw [delta, red_sub, hr, add_sub_cancel_left]

def listing (r : Reps) (x : Positions n) (p : Equiv.Perm (Fin n) × CRT.Cell) :=
  move (x ∘ p.1) (delta r x p.1 p.2)

theorem listing_inj (hr : SectionOK r) (hi : Function.Injective x) :
    Function.Injective (listing r x) := by
  rintro ⟨σ,c⟩ ⟨τ,d⟩ h
  have he (i : Fin n) : x (σ i) + delta r x σ c = x (τ i) + delta r x τ d := congrFun h i
  let A := Finset.univ.image x
  have hn : A.Nonempty := ⟨x 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hz : delta r x σ c - delta r x τ d = 0 := by
    apply Unordered.shift_zero A hn
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [← add_sub_assoc, he i, add_sub_cancel_right]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ht := sub_eq_zero.mp hz
  have hs : σ = τ := Equiv.ext fun i => hi (add_right_cancel ((he i).trans (by rw [ht])))
  have hc := congrArg CRT.reducePoint ht
  rw [red_delta hr, red_delta hr] at hc
  rw [hs,hc]

private theorem image_prod {A B C D : Type} [Fintype A] [Fintype B] [DecidableEq D]
    (f : A × B → D) (g : C → B) (P : C → Prop) (d : D) :
    d ∈ (Finset.univ ×ˢ Finset.univ.filter (fun b => ∃ t, P t ∧ g t = b)).image f ↔
      ∃ a t, P t ∧ f (a,g t) = d := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    obtain ⟨t,hp,ht⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hm).2).2
    exact ⟨a,t,hp,by rw [ht]; exact he⟩
  · rintro ⟨a,t,hp,he⟩
    exact ⟨(a,g t),Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hp,rfl⟩⟩,he⟩

theorem orbit_listing (hr : SectionOK r) (hx : x ∈ tuples n δ r R) :
    block δ (tuples n δ r R) x =
      (Finset.univ ×ˢ shifts δ).image (listing r x) := by
  obtain ⟨hi,_,hd,ho⟩ := (mem_tuples δ hr R x).mp hx
  ext y
  rw [block, Finset.mem_filter, shifts, image_prod]
  constructor
  · rintro ⟨hy,σ,t,hp,rfl⟩
    have hb := ((mem_tuples δ hr R _).mp hy).2.1
    change r (CRT.reducePoint (x (σ 0) + t)) = _ at hb
    rw [red_add] at hb
    refine ⟨σ, t, hp, ?_⟩
    have he : delta r x σ (CRT.reducePoint t) = t := by
      rw [delta, hb]
      exact add_sub_cancel_left _ _
    change move (x ∘ σ) (delta r x σ (CRT.reducePoint t)) = _
    rw [he]
  · rintro ⟨σ,t,hp,rfl⟩
    let c := CRT.reducePoint t
    have hδ : Period δ (delta r x σ c) := period_residue (red_delta hr x σ c) hp
    refine ⟨(mem_tuples δ hr R _).mpr ⟨?_, ?_, ?_, ?_⟩, σ,_,hδ,rfl⟩
    · exact fun i j e => σ.injective (hi (add_right_cancel e))
    · change r (CRT.reducePoint (x (σ 0) + delta r x σ c)) = x (σ 0) + delta r x σ c
      rw [red_add, red_delta hr, delta, add_sub_cancel]
    · exact fun i j => (dist2_move (x ∘ σ) _ i j).trans_le (hd (σ i) (σ j))
    · exact fun i => (hδ (x (σ i))).trans (ho (σ i))

theorem orbit_size (hr : SectionOK r) (hx : x ∈ tuples n δ r R) :
    (block δ (tuples n δ r R) x).card = n.factorial * (shifts δ).card := by
  rw [orbit_listing hr hx, Finset.card_image_of_injective _ (listing_inj hr
    ((mem_tuples δ hr R x).mp hx).1), Finset.card_product, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

def cellSum (K : Kernel n) (δ : Bool) (r : Reps) (R : ℝ) :=
  ∑ x ∈ base δ (tuples n δ r R), K (embed ∘ x)

theorem scale {K : Kernel n} (hk : Metric K) (hs : Cluster.Symmetric K)
    (δ : Bool) (hr : SectionOK r) (R : ℝ) :
    unordered K δ r R = ((shifts δ).card : ℝ) * cellSum K δ r R := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hn
  rw [← factorial hk hs δ hr, ordered, sum_blocks δ, cellSum, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hv : ∀ y ∈ block δ (tuples n δ r R) x, K (embed ∘ y) = K (embed ∘ x) := by
    intro y hy
    obtain ⟨σ,t,_,rfl⟩ := (Finset.mem_filter.mp hy).2
    exact (metric_move hk (x ∘ σ) t).trans (hs (embed ∘ x) σ)
  rw [Finset.sum_congr rfl hv, Finset.sum_const, orbit_size hr (choose_id hx).1,
    nsmul_eq_mul, Nat.cast_mul]

def unitKernel : Kernel 1 := fun _ => 1

theorem unit_mass (δ : Bool) (hr : SectionOK r) :
    unordered unitKernel δ r 0 = (particles δ : ℝ) := by
  have hk : Metric unitKernel := fun _ _ _ => rfl
  have hs : Cluster.Symmetric unitKernel := fun _ _ => rfl
  have h0 : forms 1 0 = {0} := by
    ext x
    rw [mem_forms, Finset.mem_singleton]
    constructor
    · exact fun h => funext fun i => by fin_cases i; exact h.1
    · rintro rfl
      refine ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
      intro i j
      rw [dist2_lattice]
      simp [sqLength, embed]
  have hs1 := factorial hk hs δ hr 0
  rw [ordered_total hk δ hr, total, h0] at hs1
  simpa [unitKernel, particles, List.ofFn_succ, Nat.factorial] using hs1.symm

def count (δ : Bool) (r : Reps) : ℕ := (base δ (tuples 1 δ r 0)).card

theorem scale_count (δ : Bool) (hr : SectionOK r) :
    (particles δ : ℝ) = ((shifts δ).card : ℝ) * (count δ r : ℝ) := by
  have hk : Metric unitKernel := fun _ _ _ => rfl
  have hs : Cluster.Symmetric unitKernel := fun _ _ => rfl
  rw [← unit_mass δ hr, scale hk hs δ hr]
  simp only [count, cellSum, unitKernel, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem count_pos (δ : Bool) (hr : SectionOK r) : 0 < count δ r := by
  have h : (0 : ℝ) < (particles δ : ℝ) := by exact_mod_cast positive_particles δ
  rw [scale_count δ hr] at h
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at h
  exact lt_irrefl _ h

def perAtom (K : Kernel n) (δ : Bool) (r : Reps) (R : ℝ) :=
  cellSum K δ r R / (count δ r : ℝ)

theorem common_eq_primitive {K : Kernel n} (hk : Metric K) (hs : Cluster.Symmetric K)
    (δ : Bool) (hr : SectionOK r) (R : ℝ) :
    Cluster.energy K δ r R = perAtom K δ r R := by
  have hp : (0 : ℝ) < ((shifts δ).card : ℝ) := by exact_mod_cast shifts_pos δ
  rw [Cluster.energy, scale hk hs δ hr, scale_count δ hr, mul_div_mul_left _ _ hp.ne', perAtom]

theorem primitive_gap (hr : SectionOK r) :
    perAtom potential32 false r radiusSq - perAtom potential32 true r radiusSq =
      1 / (8 * (particles false : ℝ)) := by
  have hs := potential32_properties.1
  have hk := potential32_properties.2.1
  rw [← common_eq_primitive hk hs false hr, ← common_eq_primitive hk hs true hr]
  exact gap_per_particle hr

theorem primitive_tie {K : Kernel n} (hk : Metric K) (hs : Cluster.Symmetric K)
    (small : n ≤ 31) {t : Reps} (hr : SectionOK r) (ht : SectionOK t) (R : ℝ) :
    perAtom K false r R = perAtom K true t R := by
  rw [← common_eq_primitive hk hs false hr, ← common_eq_primitive hk hs true ht]
  exact unordered_tie hk hs small hr ht R

/-- An arbitrary physical support has a unique representative modulo all periods. -/
theorem physical_representative (hr : SectionOK r) (hi : Function.Injective x)
    (hd : diamLE R x) (hc : complete δ x) :
    ∃! y, y ∈ base δ (tuples n δ r R) ∧
      ∃ t, Period δ t ∧ ∀ p, p ∈ Set.range x ↔ p+t ∈ Set.range y := by
  let t := Unordered.offset r x
  have ht : Period δ t := period_residue (s := 0)
    ((Unordered.offset_period hr x).trans (by simp [CRT.reducePoint]; rfl)) (period_zero δ)
  have hxy : relates δ x (move x t) := ⟨1,t,ht,rfl⟩
  have hm : move x t ∈ tuples n δ r R := by
    apply (mem_tuples δ hr R _).mpr
    refine ⟨fun _ _ e => hi (add_right_cancel e), ?_,
      fun i j => (dist2_move x t i j).trans_le (hd i j),
      fun i => (ht (x i)).trans (hc i)⟩
    change r (CRT.reducePoint (x 0 + t)) = x 0 + t
    rw [red_add, show CRT.reducePoint t = 0 from Unordered.offset_period hr x, add_zero]
    exact (add_sub_cancel (x 0) (r (CRT.reducePoint (x 0)))).symm
  have inj {y : Positions n} (hy : y ∈ base δ (tuples n δ r R)) :
      Function.Injective y := ((mem_tuples δ hr R _).mp (choose_id hy).1).1
  obtain ⟨y,⟨hy,h⟩,hu⟩ := unique_rep δ hm
  refine ⟨y,⟨hy,(real_support (inj hy)).mp (hxy.trans h)⟩,?_⟩
  intro z hz
  exact hu z ⟨hz.1,hxy.symm.trans ((real_support (inj hz.1)).mpr hz.2)⟩

theorem mixture_tie {I : Type} [Fintype I] (m : I → ℕ) [∀ i, NeZero (m i)]
    (K : ∀ i, Kernel (m i)) (bound : I → ℝ)
    (hm : ∀ i, Metric (K i)) (hs : ∀ i, Cluster.Symmetric (K i))
    (small : ∀ i, m i ≤ 31) {t : Reps} (hr : SectionOK r) (ht : SectionOK t) :
    (∑ i, perAtom (K i) false r (bound i)) = ∑ i, perAtom (K i) true t (bound i) :=
  Finset.sum_congr rfl fun i _ => primitive_tie (hm i) (hs i) (small i) hr ht _

end
end PairLab.Primitive
