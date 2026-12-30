module
public import PairLab.PairSeed
@[expose] public section

namespace PairLab.Centre
open Orientation
open scoped Classical
noncomputable section

theorem two_cycles {A : Type} [Fintype A] (f : A → A) (hf : Function.Involutive f)
    (hn : ∀ x, f x ≠ x) : Even (Fintype.card A) := by
  let j := Fintype.equivFin A
  let P := fun x => j x < j (f x)
  have toggle (x) : P (f x) ↔ ¬ P x := by
    have h := (j.injective.ne (hn x))
    simpa [P,hf x] using (lt_iff_le_and_ne (a := j (f x)) (b := j x)).trans
      (and_iff_left h)
  have eq : (Finset.univ.filter P).card = (Finset.univ.filter fun x => ¬ P x).card := by
    refine Finset.card_bij' (fun i _ => f i) (fun i _ => f i) ?_ ?_
      (fun x _ => hf x) (fun x _ => hf x)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toggle,not_not]
      exact (Finset.mem_filter.mp hi).2
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(toggle i).mpr (Finset.mem_filter.mp hi).2⟩
  refine ⟨(Finset.univ.filter P).card,?_⟩
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [← eq,Finset.card_univ] at he
  exact he.symm

variable {G X B : Type} [Group G] [AddCommGroup X] [DistribMulAction G X]
    [Fintype B] {D : B → Set X} {u w : X}

theorem agree_iff (g : G) : Agree D g 1 ↔ ∀ a, pair D (g • a) = pair D a := by
  constructor
  · intro h a
    simpa [Orientation.read] using (h (g • a)).symm
  · intro h a
    simpa [Orientation.read] using (h (g⁻¹ • a)).symm

theorem finite_sym (hit : ∃ i, u ∈ D i ∧ w ∈ D i)
    (hf : ∀ a, (shell G D a).Finite) (stab : (stabilizer G u w).Finite) :
    Finite (Sym G D) := by
  obtain ⟨j,hj,hj'⟩ := hit
  have hp := ((hf u).image2 Prod.mk (hf w)).preimage' (f := fun g : G => (g • u,g • w))
    (fun t _ => finite_fiber stab t)
  have S : {g : G | Agree D g 1}.Finite := by
    apply hp.subset
    intro g hg
    have ok (x : X) (hx : x ∈ D j) : g • x ∈ shell G D x := by
      have h : pair D (g • x) ≠ 0 := by
        rw [(agree_iff g).mp hg x]
        exact PairSeed.pair_ne_zero_iff.mpr ⟨j,hx⟩
      obtain ⟨i,hi⟩ := PairSeed.pair_ne_zero_iff.mp h
      exact ⟨⟨g,rfl⟩,i,Or.inl hi⟩
    exact ⟨_,ok _ hj,_,ok _ hj',rfl⟩
  exact S

theorem inversion [FaithfulSMul G X] (z : G) (hz : z ≠ 1) (neg : ∀ a : X, z • a = -a)
    (sym : ∀ a, pair D (-a) = pair D a) (fin : Finite (Sym G D)) :
    0 < Nat.card (Sym G D) ∧ Even (Nat.card (Sym G D)) ∧
      (Nat.card (Sym G D) = 2 → Low G D) := by
  let _ := Fintype.ofFinite (Sym G D)
  have zz : z * z = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro a
    rw [mul_smul,neg,neg,neg_neg,one_smul]
  let one : Sym G D := ⟨1,fun _ => rfl⟩
  let rev : Sym G D := ⟨z,(agree_iff _).mpr fun a => by rw [neg,sym]⟩
  have ne : rev ≠ one := fun he => hz (congrArg Subtype.val he)
  let flip : Sym G D → Sym G D := fun x => ⟨z*x.val,(agree_iff _).mpr fun a => by
    rw [mul_smul,neg,sym,(agree_iff _).mp x.property]⟩
  have invol : Function.Involutive flip := by
    intro x
    apply Subtype.ext
    change z * (z * x.val) = x.val
    rw [← mul_assoc,zz,one_mul]
  have none (x : Sym G D) : flip x ≠ x := fun h =>
    hz (mul_right_cancel (show z * x.val = 1 * x.val from
      (congrArg Subtype.val h).trans (one_mul x.val).symm))
  rw [Nat.card_eq_fintype_card]
  refine ⟨Fintype.card_pos_iff.mpr ⟨one⟩, two_cycles flip invol none, ?_⟩
  intro h g hg
  have hall : ({rev,one} : Finset (Sym G D)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [ne,h])
  let a : Sym G D := ⟨g,(agree_iff g).mpr hg⟩
  have mem : a ∈ ({rev,one} : Finset (Sym G D)) := by rw [hall]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp mem with he | he
  · have hgz : g = z := congrArg Subtype.val he
    exact Or.inr (hgz.symm ▸ neg)
  · have hg1 : g = 1 := congrArg Subtype.val (Finset.mem_singleton.mp he)
    exact Or.inl (by rw [hg1]; exact fun _ => one_smul _ _)

/-- Counting reversed ordered pairs on distinct roots in the translation quotient. -/
theorem pair_even {Y : Type} [AddCommGroup Y] (q : X →+ Y) (b : B → Y)
    (inj : Function.Injective b) (hd : ∀ i a, a ∈ D i ↔ ∃ j, b i + q a = b j) (a : X) :
    pair D (-a) = pair D a := by
  let E (a : X) := Finset.univ.filter fun p : B × B => b p.1 + q a = b p.2
  have cnt (x : X) : pair D x = ((E x).card : ℚ) := by
    have eq : (E x).image Prod.fst = Finset.univ.filter (fun i => x ∈ D i) := by
      ext i
      simp [E,hd,Finset.mem_image]
    have hi : Set.InjOn (@Prod.fst B B) (↑(E x)) := by
      intro p hp r hr h
      apply Prod.ext h
      apply inj
      exact (Finset.mem_filter.mp hp).2.symm.trans
        ((congrArg (fun z => b z + q x) h).trans (Finset.mem_filter.mp hr).2)
    rw [pair, ← eq, Finset.card_image_of_injOn hi]
  rw [cnt, cnt]
  congr 1
  refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change b p.2 + q a = b p.1
      rw [← h, map_neg, neg_add_cancel_right]⟩
  · intro p hp
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change b p.2 + q (-a) = b p.1
      rw [← h, map_neg, add_neg_cancel_right]⟩

end
end PairLab.Centre
