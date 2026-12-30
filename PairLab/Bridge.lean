module
public import PairLab.Synthesis
public import PairLab.Readings
public import PairLab.Penalty
@[expose] public section

namespace PairLab.Bridge
open Orientation Realization MvPolynomial
open scoped Classical
noncomputable section
variable {G X B I : Type} [Group G] [AddCommGroup X] [DistribMulAction G X]
  [Fintype B] [Fintype I] {D : B → Set X} {p : I → G}

def shells (G : Type) [Group G] [DistribMulAction G X] (S : Finset X) : Set X :=
  {x | ∃ a ∈ S, ∃ g : G, g • a = x}

theorem shells_move {S : Finset X} {a : X} (ha : a ∈ shells G S) (g : G) :
    g • a ∈ shells G S := by
  obtain ⟨b,hb,k,rfl⟩ := ha
  exact ⟨b,hb,g*k,mul_smul g k b⟩

theorem nonzero_finite (hf : ∀ a, (shell G D a).Finite) (S : Finset X) :
    {x ∈ shells G S | pair D x ≠ 0}.Finite := by
  have hu : (⋃ a ∈ S, shell G D a).Finite :=
    S.finite_toSet.biUnion (fun a _ => hf a)
  apply hu.subset
  rintro x ⟨⟨a,ha,g,he⟩,hn⟩
  have ne : (Finset.univ.filter fun b => x ∈ D b).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    exact hn (by rw [pair,Nat.eq_zero_of_le_zero h,Nat.cast_zero])
  obtain ⟨b,hb⟩ := ne
  exact Set.mem_biUnion ha ⟨⟨g,he⟩,b,Or.inl (Finset.mem_filter.mp hb).2⟩

theorem complete_ball (hf : ∀ a, (shell G D a).Finite) (p : I → G) (S : Finset X) :
    ∃ T : Finset X, S ⊆ T ∧ ∀ i, (∑ j ∈ T, (read D j (p i) : ℝ)^2) =
      ∑ j ∈ T, (pair D j : ℝ)^2 := by
  let U := (nonzero_finite hf S).toFinset
  have u (a : X) : a ∈ U ↔ a ∈ shells G S ∧ pair D a ≠ 0 := Set.Finite.mem_toFinset _
  let T := S ∪ U ∪ Finset.univ.biUnion (fun i : I => U.image (fun a => p i • a))
  have ut : U ⊆ T := fun _ ha => Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  have sub {x : X} (hx : x ∈ T) : x ∈ shells G S := by
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨x,hx,1,one_smul G x⟩
      · exact ((u x).mp hx).1
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact shells_move ((u a).mp ha).1 _
  refine ⟨T,fun _ ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha),?_⟩
  intro i
  let V := U.image (fun a => p i • a)
  have vt : V ⊆ T := fun _ ha => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
  have hL : (∑ j ∈ V, (read D j (p i) : ℝ)^2) = ∑ j ∈ T, (read D j (p i) : ℝ)^2 := by
    apply Finset.sum_subset vt
    intro j hj hm
    have hz : pair D ((p i)⁻¹ • j) = 0 := by
      by_contra hn
      exact hm (Finset.mem_image.mpr ⟨_,(u _).mpr ⟨shells_move (sub hj) _,hn⟩,
        smul_inv_smul _ _⟩)
    simp [Orientation.read,hz]
  have hR : (∑ j ∈ U, (pair D j : ℝ)^2) = ∑ j ∈ T, (pair D j : ℝ)^2 := by
    apply Finset.sum_subset ut
    intro j hj hm
    have hz : pair D j = 0 := by
      by_contra hn
      exact hm ((u _).mpr ⟨sub hj,hn⟩)
    simp [hz]
  rw [← hL, ← hR]
  unfold V
  rw [Finset.sum_image (MulAction.injective (p i)).injOn]
  simp only [Orientation.read,inv_smul_smul]

variable {H L K : Type} [Group H] [Fintype K] [DivisionRing L]
    [FaithfulSMul G X] {ι : H →* G} {u w : X} {v : I → X → ℝ}

/-- The low-symmetry, common-cell case, including the sphere extension.
The group algebra embedding and index hypotheses are explicit inputs. -/
theorem low_orientation (e : MonoidAlgebra ℚ H →+* L) (he : Function.Injective e)
    (tag : G → K) (onto : Function.Surjective tag) (index : Fintype.card K ≤ 48)
    (eqtag : ∀ g k, tag g = tag k ↔ ∃ t : H, ι t * g = k)
    (noTwo : ∀ t : H, ι t * ι t = 1 → t = 1)
    (low : Low G D) (order : Nat.card (Sym G D) = 2)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hf : ∀ a, (shell G D a).Finite)
    (stab : (stabilizer G u w).Finite) (pool : Readings.CommonCell D p v) :
    ∃ o : Degree.Orientation X X (Word G X (Fintype.card K / 2 - 1)),
      o.Valid 2 (Fintype.card K / 2) ∧
      (∀ b ∈ o.rows, ∀ j ∈ o.word b, j ∈ o.ball) ∧
      (o.poly o.pair).totalDegree ≤ 49 ∧ (o.frozen 2).totalDegree ≤ 3 ∧
      (∀ i, eval (v i) (o.poly o.pair) = (selected D (p i) : ℝ)) ∧
      (∀ i, eval (v i) o.normGap = 0) ∧
      ∀ i, Agree D (p i) 1 → ∀ j, eval (v i) (o.pair j) = o.base j := by
  obtain ⟨q,t,hq,ht,eq,et⟩ := Readings.realize D p u w v pool
  have sp := index_filter e he tag onto eqtag noTwo low order hit (hf u) (hf w) stab p
  obtain ⟨o,ho,heq,hcov,hbase,hd,hfr,hval⟩ :=
    materialize sp (by omega) hq ht v eq et
  obtain ⟨T,hs,hT⟩ := complete_ball hf p o.ball
  let a := {o with ball := T}
  refine ⟨a, ?_, fun b hb j hj => hs (hcov b hb j hj), hd,hfr,hval,?_,?_⟩
  · refine ⟨ho.1,ho.2.1,?_⟩
    exact fun b hb => by simpa using ho.2.2 b hb
  · intro i
    simp only [a, Degree.Orientation.normGap, map_add, map_sum, map_pow, eval_C, heq, eq,
      hbase, hT, add_neg_cancel]
  · intro i hi j
    have hh : Orientation.read D j (p i) = pair D j := by simpa [Orientation.read] using hi j
    change eval (v i) (o.pair j) = o.base j
    rw [heq,eq,hbase,hh]

end
end PairLab.Bridge
