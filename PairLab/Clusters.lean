module

public import PairLab.Counts
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Ordered configurations of n distinct lattice sites in a common period cell.
Only the first point is constrained to be a cell representative. -/
namespace PairLab.Cluster
open Geometry Physical
noncomputable section
open scoped Classical

abbrev Positions (n : ℕ) := Fin n → Lattice
abbrev Shape (n : ℕ) := Fin n → Space
abbrev Kernel (n : ℕ) := Shape n → ℝ
abbrev Reps := CRT.Cell → Lattice
def SectionOK (r : Reps) : Prop := ∀ t, CRT.reducePoint (r t) = t
def reps : Reps := Function.surjInv CRT.reduce_surjective
theorem reps_ok : SectionOK reps := Function.surjInv_eq CRT.reduce_surjective

variable {n : ℕ} [NeZero n]

def dist2 (x : Shape n) (i j : Fin n) := sqLength crystalGram (x i - x j)

def Metric (K : Kernel n) : Prop :=
  ∀ x y, (∀ i j, dist2 x i j = dist2 y i j) → K x = K y

def Symmetric (K : Kernel n) : Prop := ∀ x (σ : Equiv.Perm (Fin n)), K (x ∘ σ) = K x

def Cutoff (K : Kernel n) (R : ℝ) : Prop :=
  ∀ x, K x ≠ 0 → ∀ i j, dist2 x i j ≤ R

def diamLE (R : ℝ) (a : Positions n) : Prop := ∀ i j, dist2 (embed ∘ a) i j ≤ R

def centered (a : Positions n) : Positions n := fun i => a i - a 0
def move (a : Positions n) (t : Lattice) : Positions n := fun i => a i + t

omit [NeZero n] in
theorem dist2_lattice (a : Positions n) (i j : Fin n) :
    dist2 (embed ∘ a) i j = sqLength crystalGram (embed (a i - a j)) := by
  rw [embed_sub]; rfl

omit [NeZero n] in
theorem dist2_move (a : Positions n) (t : Lattice) (i j : Fin n) :
    dist2 (embed ∘ move a t) i j = dist2 (embed ∘ a) i j := by
  simp only [dist2_lattice, move, add_sub_add_right_eq_sub]

theorem dist2_center (a : Positions n) (i j : Fin n) :
    dist2 (embed ∘ centered a) i j = dist2 (embed ∘ a) i j := by
  simp only [dist2_lattice, centered, sub_sub_sub_cancel_right]

omit [NeZero n] in
theorem metric_move {K : Kernel n} (hk : Metric K) (a : Positions n) (t : Lattice) :
    K (embed ∘ move a t) = K (embed ∘ a) := hk _ _ (dist2_move a t)

theorem red_add (r s : Lattice) :
    CRT.reducePoint (r + s) = CRT.reducePoint r + CRT.reducePoint s := by
  simp only [CRT.reducePoint, Pi.add_apply, Int.cast_add, Prod.mk_add_mk]

theorem red_sub (r s : Lattice) :
    CRT.reducePoint (r - s) = CRT.reducePoint r - CRT.reducePoint s := by
  simp only [CRT.reducePoint, Pi.sub_apply, Int.cast_sub, Prod.mk_sub_mk]

def good (R : ℝ) (a : Positions n) : Prop :=
  a 0 = 0 ∧ Function.Injective a ∧ diamLE R a

theorem finite_good (n : ℕ) [NeZero n] (R : ℝ) : {a : Positions n | good R a}.Finite := by
  have h := Set.Finite.pi' (t := fun _ : Fin n => {r : Lattice | sqLength crystalGram (embed r) ≤ R})
    (fun _ => finite_lattice_ball R)
  apply h.subset
  intro a ha i
  have h0 := ha.2.2 i 0
  rw [dist2_lattice, ha.1, sub_zero] at h0
  exact h0

def forms (n : ℕ) [NeZero n] (R : ℝ) : Finset (Positions n) :=
  (finite_good n R).toFinset

theorem mem_forms (R : ℝ) (a : Positions n) : a ∈ forms n R ↔ good R a :=
  Set.Finite.mem_toFinset _

def placed (r : Reps) (p : Positions n × CRT.Cell) := move p.1 (r p.2)

def complete (δ : Bool) (a : Positions n) : Prop := ∀ i, pattern δ (a i) = 1

def pairs (n : ℕ) [NeZero n] (δ : Bool) (r : Reps) (R : ℝ) :=
  ((forms n R) ×ˢ (Finset.univ : Finset CRT.Cell)).filter fun p => complete δ (placed r p)

def tuples (n : ℕ) [NeZero n] (δ : Bool) (r : Reps) (R : ℝ) :=
  (pairs n δ r R).image (placed r)
theorem mem_pairs (δ : Bool) (r : Reps) (R : ℝ) (p : Positions n × CRT.Cell) :
    p ∈ pairs n δ r R ↔ good R p.1 ∧ complete δ (placed r p) := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, mem_forms]

theorem placed_inj (δ : Bool) {r : Reps} (hr : SectionOK r) (R : ℝ) :
    Set.InjOn (placed (n := n) r) (↑(pairs n δ r R)) := by
  rintro ⟨a,t⟩ ha ⟨b,u⟩ hb h
  have eq : ∀ i, a i + r t = b i + r u := fun i => congrFun h i
  have za : a 0 = 0 := ((mem_pairs δ r R _).mp ha).1.1
  have zb : b 0 = 0 := ((mem_pairs δ r R _).mp hb).1.1
  have eq0 := eq 0
  rw [za, zb, zero_add, zero_add] at eq0
  have ht : t = u := (hr t).symm.trans ((congrArg CRT.reducePoint eq0).trans (hr u))
  subst u
  have : a = b := funext fun i => add_right_cancel (eq i)
  rw [this]
theorem mem_tuples (δ : Bool) {r : Reps} (hr : SectionOK r) (R : ℝ) (x : Positions n) :
    x ∈ tuples n δ r R ↔ Function.Injective x ∧ r (CRT.reducePoint (x 0)) = x 0 ∧
      diamLE R x ∧ complete δ x := by
  rw [tuples, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,t⟩, hp, rfl⟩
    obtain ⟨⟨ha,hi,hd⟩,hc⟩ := (mem_pairs δ r R _).mp hp
    change a 0 = 0 at ha
    refine ⟨fun i j h => hi (add_right_cancel (show a i + r t = a j + r t from h)), ?_, ?_, hc⟩
    · change r (CRT.reducePoint (a 0 + r t)) = a 0 + r t
      rw [ha, zero_add, hr t]
    · intro i j
      exact (dist2_move a (r t) i j).trans_le (hd i j)
  · rintro ⟨hi,hx,hd,hc⟩
    let p := (centered x, CRT.reducePoint (x 0))
    have he : placed r p = x := by
      funext i
      change x i - x 0 + r (CRT.reducePoint (x 0)) = x i
      rw [hx, sub_add_cancel]
    refine ⟨p, (mem_pairs δ r R _).mpr ⟨⟨sub_self _, ?_, ?_⟩, by rw [he]; exact hc⟩, he⟩
    · intro i j hij
      exact hi (sub_left_inj.mp (show x i - x 0 = x j - x 0 from hij))
    · intro i j
      exact (dist2_center x i j).trans_le (hd i j)

omit [NeZero n] in
theorem all_iff (δ : Bool) (a : Positions n) (t : Lattice) :
    (List.ofFn a).all (fun v => decide (pattern δ (v + t) = 1)) ↔ complete δ (move a t) := by
  simp [List.all_eq_true, List.mem_ofFn, complete, move]

def ordered (K : Kernel n) (δ : Bool) (r : Reps) (R : ℝ) : ℝ :=
  ∑ x ∈ tuples n δ r R, K (embed ∘ x)

theorem ordered_eq {K : Kernel n} (hk : Metric K) (δ : Bool) {r : Reps} (hr : SectionOK r)
    (R : ℝ) : ordered K δ r R =
    ∑ a ∈ forms n R, K (embed ∘ a) * (copies δ r (List.ofFn a) : ℝ) := by
  unfold ordered tuples
  rw [Finset.sum_image (placed_inj δ hr R)]
  unfold pairs
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  unfold copies
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [placed, metric_move hk, all_iff, mul_ite, mul_one, mul_zero]

end
end PairLab.Cluster
