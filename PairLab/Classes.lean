module
public import PairLab.SignLift

@[expose] public section

/-! Orbit-level splitting using polynomials evaluated at the original rows.
A relation test is constant on all translations, even on rows not used in
an interpolation step. This prevents choosing a privileged representative. -/
namespace PairLab.Slice
open Spectrum Splitting
open scoped Classical
noncomputable section

variable {α β U : Type} {p : α → U → ℝ} {key : α → β}

def pulled (p : α → U → ℝ) (key : α → β) (n : ℕ) : Submodule ℝ (β → ℝ) where
  carrier := {f | f ∘ key ∈ (polynomials p).level n}
  add_mem' := fun {a b} hf hg => Submodule.add_mem ((polynomials p).level n)
    (show a ∘ key ∈ _ from hf) (show b ∘ key ∈ _ from hg)
  zero_mem' := Submodule.zero_mem ((polynomials p).level n)
  smul_mem' := by
    intro c f hf
    change c • (f ∘ key) ∈ (polynomials p).level n
    exact Submodule.smul_mem _ c hf

def tests (p : α → U → ℝ) (key : α → β) : Tests β where
  level := pulled p key
  one := fun n => (polynomials p).one n
  mono := fun _ _ h _ hf => (polynomials p).mono h hf
  mul := by
    intro n m f g hf hg
    exact (polynomials p).mul (p := f ∘ key) (q := g ∘ key) hf hg

def Stable (key : α → β) {V : Type} (z : α → V) : Prop :=
  ∀ i j, key i = key j → z i = z j

private theorem descend {A : Finset β} {x y : α} {f : α → ℝ} {n : ℕ}
    (onto : Function.Surjective key) (hx : key x ∈ A) (hy : key y ∈ A)
    (hf : f ∈ (polynomials p).level n) (stable : Stable key f)
    (a : f x = 1) (b : f y = 0) (binary : ∀ i, key i ∈ A → f i = 0 ∨ f i = 1) :
    ∃ (u : β → ℝ) (i j : β), i ∈ A ∧ j ∈ A ∧ u i ≠ u j ∧
      ∀ c ∈ A.image u, ∃ v ∈ (tests p key).level n, ∀ i ∈ A, v i = if u i = c then 1 else 0 := by
  let u := f ∘ Function.surjInv onto
  have he (i) : u (key i) = f i := stable _ _ (Function.surjInv_eq onto _)
  have hu : u ∈ (tests p key).level n := by
    change u ∘ key ∈ (polynomials p).level n
    rwa [show u ∘ key = f from funext he]
  have hb (i) (hi : i ∈ A) : u i = 0 ∨ u i = 1 :=
    binary (Function.surjInv onto i) (by rwa [Function.surjInv_eq onto])
  refine ⟨u,key x,key y,hx,hy,by rw [he,he,a,b]; exact one_ne_zero,?_⟩
  intro c hc
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  rcases hb i hi with e | e
  · refine ⟨_,Submodule.sub_mem _ ((tests p key).one n) hu,?_⟩
    intro j hj
    rcases hb j hj with h | h <;> simp [Pi.sub_apply,e,h]
  · refine ⟨u,hu,?_⟩
    intro j hj
    rcases hb j hj with h | h <;> simp [e,h]

def Separate (p : α → U → ℝ) (key : α → β) (A : Finset β) : Prop :=
  ∃ (u : β → ℝ) (i j : β), i ∈ A ∧ j ∈ A ∧ u i ≠ u j ∧
    ∀ c ∈ A.image u, ∃ v ∈ (tests p key).level 8, ∀ i ∈ A, v i = if u i = c then 1 else 0

section
variable [Fintype α] {x y : α} {A : Finset β} {z : α → ℂ}

theorem separate_powers (onto : Function.Surjective key) (hx : key x ∈ A) (hy : key y ∈ A)
    (stable : Stable key z) (h : z x ≠ z y) (read : ∀ k : ℕ, Read p 8 (fun i => z i ^ k)) :
    Separate p key A := by
  obtain ⟨f,hf,he⟩ := Read.indicator read (z x) Finset.univ
  have e (i : α) := he i (Finset.mem_univ i)
  refine descend onto hx hy hf (fun i j hij => by rw [e,e,stable i j hij])
    (by simp [e x]) (by simp [e y, Ne.symm h]) ?_
  intro i _
  rw [e]
  split <;> simp

omit [Fintype α] in
theorem separate_sign (onto : Function.Surjective key) (hx : key x ∈ A) (hy : key y ∈ A)
    (stable : Stable key z) (one : z x = 1) (ne : z y ≠ 1)
    (hz : Read p 8 z) (sq : ∀ i, key i ∈ A → z i ^ 2 = 1) : Separate p key A := by
  let f (i : α) := (2⁻¹ : ℝ) * (1 + (z i).re)
  have read : f ∈ (polynomials p).level 8 := Submodule.smul_mem _ (2⁻¹ : ℝ)
    (Submodule.add_mem _ ((polynomials p).one 8) hz.1)
  have ey := (sq_eq_one_iff.mp (sq y hy)).resolve_left ne
  refine descend onto hx hy read (fun i j hij => by simp only [f,stable i j hij])
    (by norm_num [f,one]) (by norm_num [f,ey]) ?_
  intro i hi
  rcases sq_eq_one_iff.mp (sq i hi) with e | e <;> norm_num [f,e]
end

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : α}

def Covariant (w : Witness p (Dual G) x y) (key : α → β) : Prop :=
  ∀ i j, key i = key j → ∃ t : G, ∀ l,
    val (w.phase i l) = val (w.phase j l) * w.freq l t

namespace Covariant
variable {w : Witness p (Dual G) x y} (h : Covariant w key)
include h

omit [Fintype G] in
theorem prod : Stable key (fun a => val (∑ l, w.phase a l)) := by
  intro i j hij
  obtain ⟨t,ht⟩ := h i j hij
  simp only [value_sum,ht,Finset.prod_mul_distrib,← AddChar.sum_apply,w.zero,AddChar.zero_apply,
    mul_one]

omit [Fintype G] in
theorem relation (S : Finset (Fin w.m)) (c : Fin w.m → ℤ)
    (zero : ∑ l ∈ S, c l • w.freq l = 0) : Stable key (fun a => val (w.rel S c a)) := by
  intro i j hij
  obtain ⟨t,ht⟩ := h i j hij
  have hu : ∏ l ∈ S, w.freq l t ^ c l = 1 := by
    simp only [← AddChar.zsmul_apply, ← AddChar.sum_apply, zero,AddChar.zero_apply]
  have hd : ∏ l ∈ S, w.freq l t ^ (2 * c l) = 1 := by
    calc
      _ = ∏ l ∈ S, (w.freq l t ^ c l) * (w.freq l t ^ c l) := by
        apply Finset.prod_congr rfl
        intro l _
        rw [mul_comm (2:ℤ), zpow_mul, show (2:ℤ) = ↑(2:ℕ) by decide,zpow_natCast,sq]
      _ = 1 := by rw [Finset.prod_mul_distrib,hu,one_mul]
  simp only [Witness.rel,value_sum,val_doubled_smul,ht,mul_zpow, Finset.prod_mul_distrib,
    hd,mul_one]

theorem separate [Fintype α] {A : Finset β} (onto : Function.Surjective key)
    (hx : key x ∈ A) (hy : key y ∈ A) (rank : Thin (Dual G)) : Separate p key A := by
  by_contra hn
  have all (i : α) (hi : key i ∈ A) : 2 • (∑ j, w.phase i j) = 0 := by
    rw [two_nsmul,← Finset.sum_add_distrib]
    refine four_suffices rank w.m w.freq _ ?_ w.zero
    intro S c size eq
    simp only [← two_nsmul]
    change w.rel S c i = 0
    by_contra he
    apply hn
    refine separate_powers onto hx hi (h.relation S c eq) ?_ (w.rel_read S c size)
    rw [show w.rel S c x = 0 from by simp [Witness.rel,w.base], val_zero]
    exact Ne.symm ((val_eq_one _).not.mpr he)
  apply hn
  have hz : Read p 8 (fun a => val (∑ l, w.phase a l)) :=
    (read_sum Finset.univ w.phase w.linear).mono (by simpa using w.small)
  refine separate_sign onto hx hy h.prod ?_ ((val_eq_one _).not.mpr w.changes) hz ?_
  · simp [w.base,val_zero]
  · intro i hi
    rw [← val_smul,all i hi,val_zero]
end Covariant

def OrbitKey (f : α → G → ℚ) (key : α → β) : Prop :=
  ∀ i j, key i = key j ↔ ∃ t, f i = shift t (f j)

theorem split_classes [Fintype α] {f : α → G → ℚ} (thin : Thin (Dual G))
    (data : LayerData p f) (orb : OrbitKey f key) (onto : Function.Surjective key) :
    Splits (tests p key) 8 := by
  intro S size
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp size
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  have sep : ¬ EqualProducts (f x) (f y) 8 := by
    intro h
    obtain ⟨t,ht⟩ := reconstruct thin (data.1 x) (data.1 y) h
    exact ne ((orb x y).mpr ⟨t,ht.symm⟩)
  obtain ⟨w,hw⟩ := ratio_witness data sep
  have stable : Covariant w key := by
    intro i j h
    obtain ⟨t,ht⟩ := (orb i j).mp h
    refine ⟨-t,fun l => ?_⟩
    rw [hw,hw,ratio,ratio,ht,shift_hat,mul_div_right_comm]
  exact stable.separate onto ha hb thin

theorem class_poly [Fintype α] {f : α → G → ℚ} (thin : Thin (Dual G))
    (data : LayerData p f) (orb : OrbitKey f key)
    (T : Finset α) {d : ℕ} (small : (T.image key).card < 2^d)
    (sat : ∀ i j, key i = key j → i ∈ T → j ∈ T) :
    ∃ q : MvPolynomial U ℝ, q.totalDegree ≤ 8*d ∧
      (∀ i ∈ T, MvPolynomial.eval (p i) q = 0) ∧ ∀ i, i ∉ T → 1 ≤ MvPolynomial.eval (p i) q := by
  let k : α → Set.range key := Set.rangeFactorization key
  have sur : Function.Surjective k := Set.rangeFactorization_surjective
  have ok : OrbitKey f k := by
    intro i j
    rw [Subtype.ext_iff]
    exact orb i j
  let _ : Fintype (Set.range key) := Fintype.ofSurjective k sur
  have size : (T.image k).card < 2^d := by
    rw [← Finset.card_image_of_injective (T.image k) (show Function.Injective (fun z : Set.range key => z.val) from Subtype.val_injective),
      Finset.image_image]
    exact small
  obtain ⟨a,ha,zero,pos⟩ := Splitting.selector (split_classes thin data ok sur) size
  change a ∘ k ∈ (polynomials p).level (8*d) at ha
  obtain ⟨q,hq,eq⟩ := ha
  refine ⟨q,hq,fun i hi => (eq i).trans (zero _ (Finset.mem_image_of_mem _ hi)),?_⟩
  intro i hi
  rw [eq]
  apply pos
  intro hk
  obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hk
  exact hi (sat j i (congrArg Subtype.val hji) hj)

end
end PairLab.Slice
