module

public import PairLab.EuclideanPair

@[expose] public section

/-!
The representatives used for the primitive one-particle sum are sites of
a genuine Euclidean cell. Its shifts are the full group of real periods.
-/
namespace PairLab.PairCell
open Geometry Primitive Cluster EuclideanPair
open scoped Classical
noncomputable section

def periods (δ : Bool) : AddSubgroup Lattice where
  carrier := {t | Period δ t}
  zero_mem' := period_zero δ
  add_mem' := Period.add
  neg_mem' := Period.neg

abbrev Sites (δ : Bool) := ↥(base δ (tuples 1 δ reps 0))

def shift (δ : Bool) : periods δ →+ E where
  toFun t := pos (embed t.val)
  map_zero' := by
    change pos (embed 0) = 0
    rw [show embed 0 = 0 by funext i; simp [embed], map_zero]
  map_add' t u := by
    change pos (embed (t.val + u.val)) = _
    rw [PhysicalSpace.embed_add, map_add]

def site (δ : Bool) (i : Sites δ) : E := pos (embed (i.val 0))

theorem finite (δ : Bool) (R : ℝ) :
    {u : periods δ | ‖shift δ u‖ ≤ R}.Finite := by
  have hi : Function.Injective (fun u : periods δ => u.val) := Subtype.val_injective
  apply ((Physical.finite_lattice_ball (R ^ 2)).preimage hi.injOn).subset
  intro t ht
  change sqLength crystalGram (embed t.val) ≤ R ^ 2
  rw [← pos_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

theorem locate (δ : Bool) (i : Sites δ) (t : periods δ) :
    site δ i + shift δ t = pos (embed (i.val 0 + t.val)) := by
  rw [PhysicalSpace.embed_add, map_add]
  rfl

theorem distinct (δ : Bool) :
    Function.Injective (fun z : Sites δ × periods δ => site δ z.1 + shift δ z.2) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ he
  change site δ i + shift δ t = site δ j + shift δ u at he
  rw [locate, locate] at he
  have eq := PhysicalSpace.embed_inj (pos.injective he)
  have hr : relates δ i.val j.val := by
    refine ⟨1, t.val - u.val, Period.add t.property (Period.neg u.property), ?_⟩
    funext k
    change j.val k = i.val k + (t.val - u.val)
    rw [Subsingleton.elim k (0 : Fin 1), ← add_sub_assoc, eq, add_sub_cancel_right]
  have hij : i = j := Subtype.ext
    ((choose_id i.property).2.symm.trans
      ((choose_eq _ hr).trans (choose_id j.property).2))
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))

def cell (δ : Bool) : Packing.Cell (Sites δ) (periods δ) E where
  site := site δ
  shift := shift δ
  finite := finite δ
  distinct := distinct δ

theorem range (δ : Bool) : Set.range (cell δ).y = X δ := by
  ext y
  constructor
  · rintro ⟨⟨i, t⟩, rfl⟩
    change site δ i + shift δ t ∈ X δ
    rw [locate, mem_X, PhysicalSpace.mem_crystal]
    have hp : Period δ t.val := t.property
    rw [hp]
    exact ((mem_tuples δ reps_ok 0 _).mp (choose_id i.property).1).2.2.2 0
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    let x : Positions 1 := fun _ => r
    have hi : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
    have hd : diamLE 0 x := by
      intro i j
      simp [dist2, x, sqLength]
    obtain ⟨i, ⟨hm, t, ht, h⟩, _⟩ :=
      physical_representative reps_ok hi hd (show complete δ x from fun _ => hr)
    obtain ⟨k, hk⟩ := (h r).mp ⟨0, rfl⟩
    rw [Subsingleton.elim k (0 : Fin 1)] at hk
    refine ⟨(⟨i, hm⟩, ⟨-t, ht.neg⟩), ?_⟩
    rw [Packing.Cell.y]
    change site δ ⟨i, hm⟩ + shift δ ⟨-t, ht.neg⟩ = _
    rw [locate]
    change pos (embed (i 0 + -t)) = pos (embed r)
    rw [hk, add_neg_cancel_right]

theorem full (δ : Bool) (v : E) :
    (∀ y, y ∈ X δ ↔ y + v ∈ X δ) ↔ ∃ t, (cell δ).shift t = v := by
  obtain ⟨a, rfl⟩ := pos.surjective v
  have eq : (∀ y, y ∈ X δ ↔ y + pos a ∈ X δ) ↔ PhysicalSpace.RealPeriod δ a := by
    constructor
    · intro h y
      simpa only [← map_add, mem_X] using h (pos y)
    · intro h y
      obtain ⟨z, rfl⟩ := pos.surjective y
      rw [← map_add, mem_X, mem_X]
      exact h z
  rw [eq, PhysicalSpace.all_periods]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.val, t.property, pos.injective ht⟩

theorem card (δ : Bool) : Fintype.card (Sites δ) = Primitive.count δ reps :=
  Fintype.card_coe _

theorem presentation (δ : Bool) :
    ∃ (I Λ : Type) (_ : Fintype I) (_ : Nonempty I) (_ : AddCommGroup Λ)
      (C : Packing.Cell I Λ E), Set.range C.y = X δ ∧
      (∀ v : E, (∀ y, y ∈ X δ ↔ y + v ∈ X δ) ↔ ∃ t, C.shift t = v) ∧
      Fintype.card I = Primitive.count δ reps := by
  have hn : Nonempty (Sites δ) :=
    Fintype.card_pos_iff.mp ((card δ).symm ▸ count_pos δ reps_ok)
  exact ⟨Sites δ, periods δ, inferInstance, hn, inferInstance,
    cell δ, range δ, full δ, card δ⟩

end
end PairLab.PairCell
