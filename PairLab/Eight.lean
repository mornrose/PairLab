module

public import PairLab.ComplexRead
public import Mathlib.Algebra.Group.TypeTags.Basic

@[expose] public section

/-! Short tests suffice for *splitting*, not only pairwise separation.
For a changing doubled relation all powers are readable in the same degree.
If every doubled relation is fixed, the residual short product is a sign. -/
namespace PairLab.Slice
open scoped Classical
open Splitting
noncomputable section

abbrev Phase := Additive ℂˣ
def val (z : Phase) : ℂ := z.toMul.val

theorem val_zero : val 0 = 1 := rfl
theorem val_add (u v : Phase) : val (u + v) = val u * val v := rfl
theorem val_smul (k : ℕ) (v : Phase) : val (k • v) = val v ^ k := by
  induction k with
  | zero => rw [zero_smul,val_zero,pow_zero]
  | succ k ih => rw [succ_nsmul,val_add,ih,pow_succ]

theorem val_eq_one (v : Phase) : val v = 1 ↔ v = 0 := by
  constructor
  · exact fun h => congrArg Additive.ofMul (Units.ext h)
  · rintro rfl; rfl

variable {α U A : Type} [AddCommGroup A] {p : α → U → ℝ}

def FourSuffices (A : Type) [AddCommGroup A] : Prop :=
  ∀ (m : ℕ) (u : Fin m → A) (v : Fin m → Phase),
    (∀ (S : Finset (Fin m)) (c : Fin m → ℤ), S.card ≤ 4 →
      (∑ i ∈ S, c i • u i) = 0 → (∑ i ∈ S, c i • v i) = 0) →
      (∑ i, u i) = 0 → (∑ i, v i) = 0

/-- A separating zero-sum frequency tuple. The denominator in each phase
ratio is taken from the reference configuration. -/
structure Witness (p : α → U → ℝ) (A : Type) [AddCommGroup A] (x y : α) where
  m : ℕ
  small : m ≤ 8
  freq : Fin m → A
  zero : ∑ i, freq i = 0
  phase : α → Fin m → Phase
  base : ∀ j, phase x j = 0
  changes : (∑ j, phase y j) ≠ 0
  linear : ∀ j, Read p 1 (fun i => val (phase i j))
  powers : ∀ j (k : ℤ), Read p 2 (fun i => val (k • (2 • phase i j)))

variable {x y : α}

theorem read_sum {ι : Type} (S : Finset ι) (f : α → ι → Phase) {k : ℕ}
    (hf : ∀ j, Read p k (fun i => val (f i j))) :
    Read p (S.card*k) (fun i => val (∑ j ∈ S, f i j)) := by
  have eq : ∀ i, val (∑ j ∈ S, f i j) = ∏ j ∈ S, val (f i j) := by
    intro i
    induction S using Finset.induction_on with
    | empty => simp [val_zero]
    | @insert a S ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,val_add,ih]
  simp_rw [eq]
  exact Read.prod S _ (fun j _ => hf j)

private theorem nsum {ι : Type} (t : ℕ) (S : Finset ι) (f : ι → Phase) :
    t • (∑ j ∈ S, f j) = ∑ j ∈ S, t • f j := by
  induction t with
  | zero => simp
  | succ k ih => simp only [succ_nsmul,ih,Finset.sum_add_distrib]

namespace Witness
variable (w : Witness p A x y)

def rel (S : Finset (Fin w.m)) (c : Fin w.m → ℤ) (a : α) :=
  ∑ j ∈ S, c j • (2 • w.phase a j)

theorem rel_read (S : Finset (Fin w.m)) (c : Fin w.m → ℤ)
    (small : S.card ≤ 4) (t : ℕ) :
    Read p 8 (fun i => val (w.rel S c i) ^ t) := by
  have eq (i : α) : val (w.rel S c i) ^ t =
      val (∑ j ∈ S, ((t : ℤ) * c j) • (2 • w.phase i j)) := by
    simp only [← val_smul, rel, nsum, mul_smul, natCast_zsmul]
  simp_rw [eq]
  exact (read_sum (k:=2) S _ (fun j => w.powers j _)).mono (by omega)

include w in
theorem divides {s : Finset α} (hx : x ∈ s) (hy : y ∈ s) (rank : FourSuffices A) :
    Divides p 8 s := by
  by_contra hn
  have all (i : α) (hi : i ∈ s) : 2 • (∑ j, w.phase i j) = 0 := by
    rw [nsum]
    refine rank w.m w.freq _ ?_ w.zero
    intro S c size _
    change w.rel S c i = 0
    by_contra h
    have h0 : w.rel S c x = 0 := by simp [rel,w.base]
    apply hn
    refine divides_powers (z := fun a => val (w.rel S c a)) hx hi ?_ (w.rel_read S c size)
    rw [h0,val_zero]
    exact Ne.symm ((val_eq_one _).not.mpr h)
  apply hn
  let z := fun i => val (∑ j, w.phase i j)
  have hz : Read p 8 z :=
    (read_sum Finset.univ w.phase w.linear).mono (by simpa using w.small)
  refine divides_sign (z:=z) hx hy ?_ ((val_eq_one _).not.mpr w.changes) hz ?_
  · simp [z,w.base,val_zero]
  · intro i hi
    rw [show z i = val (∑ j, w.phase i j) by rfl, ← val_smul, all i hi, val_zero]
end Witness

theorem split_eight (rank : FourSuffices A)
    (sep : ∀ x y : α, x ≠ y → Nonempty (Witness p A x y)) :
    Splits (polynomials p) 8 := by
  intro s size
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp size
  obtain ⟨w⟩ := sep x y hne
  exact w.divides hx hy rank

end
end PairLab.Slice
