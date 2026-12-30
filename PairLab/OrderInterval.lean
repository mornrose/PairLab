module

public import PairLab.One
public import PairLab.PairLeft
public import PairLab.PairRight
public import PairLab.PairEquality

@[expose] public section

/-! Match the two energy definitions support by support. One uses the
actual real cell and one uses lattice tuples with the physical Gram form.
This identifies the lower obstruction with the upper bound's order problem. -/
namespace PairLab.OrderInterval
open EuclideanPair Geometry Cluster Packing Periodize Primitive MatchPair
open scoped Classical
noncomputable section

variable {I Λ : Type} [AddCommGroup Λ] (C : Cell I Λ E) (δ : Bool)
    (range : Set.range C.y = X δ) (full : MatchPair.Full C δ)
    (K : KernelLaw.Kernels E) {R M : ℝ} (reg : KernelLaw.Regular K R M)

include range full reg in
theorem part_eq (A : Finset (Support I Λ)) (rep : KernelLaw.Reps K C A)
    (n : ℕ) [NeZero n] :
    SupportSum.part K C A n = cellSum (MatchPair.lift K n) δ reps (R^2) := by
  apply SupportSum.via_relation _ _ _ _ (Links C)
  · intro T ht
    obtain ⟨mem,card⟩ := Finset.mem_filter.mp ht
    exact MatchPair.left C δ range full K reg n T card (rep.1 T mem).2.2
  · exact MatchPair.right C δ range K reg A rep n
  · intro T ht y _ h
    exact MatchPair.same C K reg T (Finset.mem_filter.mp ht).2 y h
  · exact fun T ht => (rep.1 T (Finset.mem_filter.mp ht).1).2.2

abbrev Orders := ↥(Finset.Icc (2 : ℕ) 31)

instance orders_pos (n : Orders) : NeZero n.val :=
  ⟨(lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp n.property).1).ne'⟩

def old (δ : Bool) (K : KernelLaw.Kernels E) (R : ℝ) :=
  ∑ n : Orders, perAtom (MatchPair.lift K n.val) δ reps (R^2)

include range full reg in
theorem agree [Fintype I] (card : Fintype.card I = count δ reps)
    (small : ∀ n, 32 ≤ n → ∀ x, K n x = 0) {e : ℝ} (energy : One.Energy K C e) :
    e = old δ K R := by
  have hc := (One.energy_iff K C reg e).mp energy
  obtain ⟨A,rep⟩ := hc.1
  rw [←hc.2 A rep,SupportSum.split_energy K C A rep small,old]
  apply Finset.sum_congr rfl
  intro n _
  rw [part_eq C δ range full K reg A rep n.val,card,perAtom]


include reg in
theorem tie : old false K R = old true K R := by
  apply Finset.sum_congr rfl
  intro n _
  exact primitive_tie (MatchPair.metric K reg n.val) (MatchPair.symmetric K reg n.val)
    (Finset.mem_Icc.mp n.property).2 reps_ok reps_ok _

theorem crystal : UpperBound.Crystal (X δ) :=
  ⟨nonempty δ,local_fin δ,repeats δ⟩

/-- No restriction on the energy level of the minimum or on the
stability constant. The contradiction uses a single other crystal. -/
theorem obstruction {m : ℕ} (h : One.Possible m (X false)) : 32 ≤ m := by
  by_contra! hm
  obtain ⟨K,R,M,e₀,good,sel⟩ := h
  have reg : KernelLaw.Regular K R M :=
    ⟨good.nonneg.1,good.nonneg.2,good.smooth,good.bound,good.symmetric,
      good.invariant,good.range,fun n bad => good.order n (fun hn =>
        bad ⟨hn.1,hn.2.trans (by omega)⟩)⟩
  have small (n : ℕ) (hn : 32 ≤ n) := good.order n (by omega)
  have eval (δ : Bool) : old δ K R = e₀ ↔ X δ ∈ Ground.copies (X false) := by
    obtain ⟨J,Γ,fi,ne,grp,D,eq,all,card⟩ := PairCell.presentation δ
    obtain ⟨e,he,_,crit⟩ := sel J Γ D (by rw [eq]; exact crystal δ)
    rw [← agree D δ eq all K reg card small he]
    rw [eq] at crit
    exact crit
  have exact0 := (eval false).mpr (UpperBound.reflexive _)
  exact different ((eval true).mp ((tie K reg).symm.trans exact0))

/-- The same notion of physical support, cell energy and unique phase
occurs on both sides. -/
theorem bounds : 32 ≤ One.K_one ∧ One.K_one ≤ 105 :=
  ⟨obstruction (One.least.1 E (X false) (crystal false)),One.at_most⟩


/-- The worst case is achieved by a crystal, even though no finite
bound is imposed on the size of its primitive cell. -/
theorem worst_case :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (Y : Set V),
      UpperBound.Crystal Y ∧ IsLeast {m | One.Possible m Y} One.K_one := by
  by_contra! none
  have lower := bounds.1
  have smaller : One.Universal (One.K_one - 1) := by
    intro V g h Y hy
    by_contra bad
    apply none V g h Y hy
    refine ⟨One.least.1 V Y hy, ?_⟩
    intro n hn
    by_contra! lt
    exact bad (One.Possible.mono hn (by omega))
  have := One.least.2 smaller
  omega

end
end PairLab.OrderInterval
