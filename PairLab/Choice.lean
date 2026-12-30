module
public import PairLab.Assembly
public import PairLab.TargetSize
public import PairLab.TransClass
public import PairLab.LocalTable
public import PairLab.Poles

@[expose] public section

/-! Orbit selection on the full Boolean cube. All translates of a target
are roots of the same polynomial, without increasing the degree. -/
namespace PairLab.LocalChoice
open Slice Degree MvPolynomial GroupLayers Splitting
open scoped Classical
noncomputable section
variable {α U G J B : Type} [Fintype α] [Fintype J] [AddCommGroup G] [Fintype G]

def Good (p : α → U → ℝ) (n : ℕ) (goal : α → Prop) : Prop :=
  ∃ q : Poly U, q.totalDegree ≤ n ∧
    (∀ i, goal i → eval (p i) q = 0) ∧ ∀ i, ¬ goal i → 1 ≤ eval (p i) q

structure Data (p : α → U → ℝ) (f : α → G → ℚ) (key : α → B) (V : J → Poly U) : Prop where
  thin : Thin (Spectrum.Dual G)
  deg : ∀ i, (V i).totalDegree ≤ 4
  orbit : OrbitKey f key
  stable : Stable key (GroupLayers.read V ∘ p)
  layer : ∀ b, LayerData (fun i : {i // GroupLayers.read V (p i) = b} => p i.val)
    (fun i => f i.val)

variable {p : α → U → ℝ} {f : α → G → ℚ} {key : α → B} {V : J → Poly U}
    (D : Data p f key V)

abbrev keys (p : α → U → ℝ) (key : α → B) (V : J → Poly U)
    (T : Finset α) (b : J → ℝ) :=
  (fiberTargets (GroupLayers.read V ∘ p) b T).image (fun i => key i.val)

theorem mem_fiber (T : Finset α) (label : α → B) (b : B) (i : {i // label i = b}) :
    i ∈ fiberTargets label b T ↔ i.val ∈ T := by simp [fiberTargets]

include D

theorem piece (T : Finset α) (sat : ∀ i j, key i = key j → i ∈ T → j ∈ T)
    (b : J → ℝ) {d : ℕ} (size : (keys p key V T b).card < 2^d) :
    ∃ q : Poly U, q.totalDegree ≤ 8*d ∧ ∀ i, GroupLayers.read V (p i) = b →
      (i ∈ T → eval (p i) q = 0) ∧ (i ∉ T → 1 ≤ eval (p i) q) := by
  let k := fun i : {i // GroupLayers.read V (p i) = b} => key i.val
  have hsat : ∀ i j, k i = k j → i ∈ fiberTargets (GroupLayers.read V ∘ p) b T →
      j ∈ fiberTargets (GroupLayers.read V ∘ p) b T := by
    intro i j h hi
    rw [mem_fiber] at hi ⊢
    exact sat _ _ h hi
  obtain ⟨q,hq,hz,ho⟩ := class_poly D.thin (D.layer b) (key := k)
    (fun i j => D.orbit i.val j.val) _ size hsat
  refine ⟨q,hq,fun i hi => ⟨?_,?_⟩⟩
  · exact fun h => hz ⟨i,hi⟩ ((mem_fiber T (GroupLayers.read V ∘ p) b _).mpr h)
  · exact fun h => ho ⟨i,hi⟩ fun hh => h ((mem_fiber T (GroupLayers.read V ∘ p) b _).mp hh)

theorem single (x : α) : Good p 8 (fun i => key i = key x) := by
  let label := GroupLayers.read V ∘ p
  let b := label x
  let T := Finset.univ.filter fun i => key i = key x
  have eq (i : α) : i ∈ T ↔ key i = key x := by simp [T]
  have tgt (i : α) (hi : i ∈ T) : label i ∈ ({b} : Finset (J → ℝ)) :=
    Finset.mem_singleton.mpr (D.stable i x ((eq i).mp hi))
  have sat : ∀ i j, key i = key j → i ∈ T → j ∈ T :=
    fun i j he hi => (eq j).mpr (he.symm.trans ((eq i).mp hi))
  have size : (keys p key V T b).card < 2 ^ 1 := by
    have sub : keys p key V T b ⊆ {key x} := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_singleton.mpr ((eq i.val).mp ((mem_fiber T label b i).mp hi))
    exact (Finset.card_le_card sub).trans_lt (by simp)
  let F := ∑ j, (V j - C (b j))^2
  have degree : F.totalDegree ≤ 8 := by
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show (V j - C (b j)).totalDegree ≤ 4 from ?_))
    exact (totalDegree_sub _ _).trans (max_le (D.deg j) (by simp))
  have val (i : α) : eval (p i) F = ∑ j, (label i j - b j)^2 := by
    simp only [F,map_sum,map_pow,map_sub,eval_C,label,Function.comp_apply,GroupLayers.read]
  have z (i : α) (hi : label i ∈ ({b} : Finset (J → ℝ))) : eval (p i) F = 0 := by
    rw [val,Finset.mem_singleton.mp hi]
    simp
  have pos (i : α) (hi : label i ∉ ({b} : Finset (J → ℝ))) : 0 < eval (p i) F := by
    obtain ⟨j,ne⟩ := Function.ne_iff.mp (mt Finset.mem_singleton.mpr hi)
    rw [val]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
  have goal : ∃ q : Poly U, q.totalDegree ≤ 8 ∧
      (∀ i ∈ T, eval (p i) q = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (p i) q := by
    apply assemble (t:=0) p T label {b} tgt _ _ F degree z pos
    · intro b' hb
      obtain rfl := Finset.mem_singleton.mp hb
      obtain ⟨q,hq,hv⟩ := piece D T sat b size
      exact ⟨q,by omega,hv⟩
    · intro b' hb
      refine ⟨1,by simp,?_⟩
      intro i hi
      simp [Finset.mem_singleton.mp hb,Finset.mem_singleton.mp hi]
  simpa only [Good,eq] using goal

variable {H : Type} [Group H] [Fintype H]

omit [Group H] in
theorem product_selector (a : H → α) :
    Good p (8 * Fintype.card H) (fun i => ∃ h, key i = key (a h)) := by
  choose q hq hz ho using fun h => single D (a h)
  refine ⟨∏ h, q h, (totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
  · exact (Finset.sum_le_sum (fun h _ => hq h)).trans (by simp [mul_comm])
  · rintro i ⟨h,he⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ h) (hz h i he)
  · intro i hi
    rw [map_prod]
    suffices ∀ s : Finset H, 1 ≤ ∏ h ∈ s, eval (p i) (q h) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert h s hmem ih =>
      rw [Finset.prod_insert hmem]
      exact one_le_mul_of_one_le_of_one_le (ho h i (fun e => hi ⟨h,e⟩)) ih

variable [MulAction H J] {N : Subgroup H} [N.Normal]

theorem grouped (hN : Characters.Elementary N) (hi : N.index ≤ 6)
    (hg : Fintype.card H ≤ 48) (x : J → ℝ) (a : H → α)
    (act : ∀ g, GroupLayers.read V (p (a g)) = Characters.act g x) :
    Good p 48 (fun i => ∃ g, key i = key (a g)) := by
  let L := GroupLayers.read V ∘ p
  let S := Characters.orbit H x
  let T := Finset.univ.filter fun i => ∃ g, key i = key (a g)
  have eq (i : α) : i ∈ T ↔ ∃ g, key i = key (a g) := by simp [T]
  have hit (i : α) (h : i ∈ T) : L i ∈ S := by
    obtain ⟨g,e⟩ := (eq i).mp h
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _,(D.stable i _ e).trans (act g) |>.symm⟩
  have sat : ∀ i j, key i = key j → i ∈ T → j ∈ T := by
    intro i j e h
    obtain ⟨g,he⟩ := (eq i).mp h
    exact (eq j).mpr ⟨g,e.symm.trans he⟩
  have size (b : J → ℝ) : S.card * (keys p key V T b).card ≤ 48 := by
    have sub : keys p key V T b ⊆ (TargetSize.fiber H x b).image (fun h => key (a h)) := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨g,e⟩ := (eq i.val).mp ((mem_fiber T L b i).mp hi)
      have es : L i.val = Characters.act g x := (D.stable _ _ e).trans (act g)
      exact Finset.mem_image.mpr ⟨g,TargetSize.mem_fiber.mpr (es.symm.trans i.property), e.symm⟩
    exact (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_image_le)).trans
      ((TargetSize.orbit_mul_fiber_le H x b).trans hg)

  obtain ⟨F,hF,z,hout⟩ := Characters.gate12 hN hi hg x (Finset.univ.image L)
  have goal : ∃ q : Poly U, q.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (p i) q = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (p i) q := by
    refine assemble (t := cost S.card) p T L S hit ?_ ?_ (substReads V F)
      ((subst_le _ _ 4 D.deg).trans (by omega)) ?_ ?_
    · intro b hb
      obtain ⟨d,small,budget⟩ := layer_budget (t := cost S.card) (Finset.card_pos.mpr ⟨b,hb⟩)
        (size b) (min_le_left _ _) (min_le_right _ _)
      obtain ⟨q,hq,ev⟩ := piece D T sat b small
      exact ⟨q,by omega,ev⟩
    · intro b hb
      obtain ⟨q,hq,ev⟩ := Characters.orbit_interpolation hN hi hg x b hb
      refine ⟨substReads V q, (subst_le _ _ 4 D.deg).trans ?_,?_⟩
      · exact (Nat.mul_le_mul_right _ hq).trans_eq (Nat.mul_comm _ _)
      intro i hi
      rw [eval_subst]
      exact ev (L i) hi
    · intro i hi
      rw [eval_subst]
      exact z (L i) hi
    · intro i hi
      rw [eval_subst]
      exact zero_lt_one.trans_le (hout _ (Finset.mem_image_of_mem L (Finset.mem_univ i)) hi)
  simpa only [Good,eq] using goal

theorem combined (hN : Characters.Elementary N) (hi : N.index ≤ 6)
    (hg : Fintype.card H ≤ 48) (x : J → ℝ) (a : H → α)
    (act : ∀ g, GroupLayers.read V (p (a g)) = Characters.act g x) :
    Good p (selectorCost (Fintype.card H)) (fun i => ∃ g, key i = key (a g)) := by
  unfold selectorCost
  rcases le_total (8 * Fintype.card H) 48 with h | h
  · rw [min_eq_left h]; exact product_selector D a
  · rw [min_eq_right h]; exact grouped D hN hi hg x a act

end
end PairLab.LocalChoice
