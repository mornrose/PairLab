module
public import PairLab.Witt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! One uniform bound for all diagonal block sizes. There are at most
24 choices of a nonzero null vector and two signs on its perpendicular
quotient. Using the inverse image makes the labels constant on H g. -/
namespace PairLab.Labels
open Witt
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def IsNull (a : F) (x : V) := x ≠ 0 ∧ B a x x = 0
abbrev Null (a : F) := {x : V // IsNull a x}

theorem null_eq {a : F} (x : Null a) :
    2 * x.val 0 * x.val 2 + a * x.val 1 * x.val 1 = 0 := by
  have h := x.property.2
  unfold B at h
  rw [← h]
  ring

theorem axis {a : F} (ha : a ≠ 0) (x : Null a) (h : x.val 0 = 0) :
    x.val 1 = 0 ∧ x.val 2 ≠ 0 := by
  have hn := null_eq x
  simp [h, ha] at hn
  refine ⟨hn, ?_⟩
  intro hz
  apply x.property.1
  funext i
  fin_cases i
  · exact h
  · exact hn
  · exact hz

abbrev Code := {k : F // k ≠ 0} × Option F

def code {a : F} (ha : a ≠ 0) (x : Null a) : Code :=
  if h : x.val 0 = 0 then (⟨x.val 2, (axis ha x h).2⟩,none)
  else (⟨x.val 0,h⟩,some (x.val 1))

theorem code_injective {a : F} (ha : a ≠ 0) : Function.Injective (code ha) := by
  intro x y he
  by_cases hx : x.val 0 = 0 <;> by_cases hy : y.val 0 = 0 <;> simp [code,hx,hy] at he
  · apply Subtype.ext
    funext i
    fin_cases i
    · exact hx.trans hy.symm
    · exact (axis ha x hx).1.trans (axis ha y hy).1.symm
    · exact he
  · obtain ⟨h0,h1⟩ := he
    have hn := (null_eq x).trans (null_eq y).symm
    rw [h0,h1] at hn
    have h2 := mul_left_cancel₀ (mul_ne_zero (by decide : (2 : F) ≠ 0) hy) (add_right_cancel hn)
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem code_size : Fintype.card Code = 24 := by
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ZMod.card]

variable {G : Type} [Group G]

structure Action (G : Type) [Group G] where
  a : F
  unit : a ≠ 0
  act : G → V → V
  one : ∀ v, act 1 v = v
  mul : ∀ g h v, act (g*h) v = act g (act h v)
  iso : ∀ g x y, B a (act g x) (act g y) = B a x y

namespace Action
variable (A : Action G)
def Fix (g : G) : Prop := A.act g e = e

theorem fix_mul {g h : G} (hg : A.Fix g) (hh : A.Fix h) : A.Fix (g*h) := by
  unfold Fix at *
  rw [A.mul,hh,hg]

theorem fix_inv {g : G} (hg : A.Fix g) : A.Fix g⁻¹ := by
  unfold Fix at *
  calc
    _ = A.act g⁻¹ (A.act g e) := congrArg (A.act g⁻¹) hg.symm
    _ = e := by rw [← A.mul, inv_mul_cancel,A.one]

theorem sign_mul {g h : G} (hg : A.Fix g) (hh : A.Fix h) :
    σ (A.act (g*h)) = σ (A.act g) * σ (A.act h) := by
  rw [show A.act (g*h) = A.act g ∘ A.act h from funext (A.mul g h)]
  exact σ_comp A.unit (A.iso g) hg (A.iso h) hh

theorem sign_one : σ (A.act 1) = 1 := by rw [σ,A.one]; rfl

def kernel : Subgroup G where
  carrier := {g | A.Fix g ∧ σ (A.act g) = 1}
  one_mem' := ⟨A.one _,A.sign_one⟩
  mul_mem' := by
    rintro g h ⟨hg,sg⟩ ⟨hh,sh⟩
    exact ⟨A.fix_mul hg hh,by rw [A.sign_mul hg hh,sg,sh,one_mul]⟩
  inv_mem' := by
    rintro g ⟨hg,sg⟩
    refine ⟨A.fix_inv hg,?_⟩
    have h := A.sign_mul (A.fix_inv hg) hg
    rw [inv_mul_cancel, A.sign_one,sg,mul_one] at h
    exact h.symm

theorem fifth {g : G} (hg : g ∈ A.kernel) : A.act (g^5) = id := by
  have hi : ∀ n : ℕ, A.act (g^n) = (A.act g)^[n] := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact funext A.one
    | succ n ih =>
      rw [pow_succ,Function.iterate_succ,← ih]
      exact funext (A.mul _ _)
  exact (hi 5).trans (iterate_five A.unit (A.iso g) hg.1 hg.2)

def point (g : G) : Null A.a := by
  refine ⟨A.act g⁻¹ e, ?_, ?_⟩
  · intro h
    have h1 := A.iso g⁻¹ e Witt.d
    rw [h] at h1
    simp [B,e,Witt.d] at h1
  · rw [A.iso]
    simp [B,e]

theorem same_iff (g k : G) : A.point g = A.point k ↔ A.Fix (k*g⁻¹) := by
  rw [Subtype.ext_iff]
  change A.act g⁻¹ e = A.act k⁻¹ e ↔ A.act (k*g⁻¹) e = e
  constructor
  · intro h
    rw [A.mul,h,← A.mul,mul_inv_cancel,A.one]
  · intro h
    have e' := congrArg (A.act k⁻¹) h
    rwa [← A.mul,inv_mul_cancel_left] at e'

def sectionOf (g : G) : G := Function.invFun A.point (A.point g)

theorem section_ok (g : G) : A.Fix (g * (A.sectionOf g)⁻¹) :=
  (A.same_iff _ _).mp (Function.invFun_eq ⟨g,rfl⟩)

def label (g : G) : Code × Bool :=
  (code A.unit (A.point g), decide (σ (A.act (g*(A.sectionOf g)⁻¹)) = 1))

theorem label_iff (g k : G) : A.label g = A.label k ↔ k*g⁻¹ ∈ A.kernel := by
  have keyeq : A.point g = A.point k → A.sectionOf g = A.sectionOf k :=
    fun h => congrArg (Function.invFun A.point) h
  constructor
  · intro h
    have hp := code_injective A.unit (congrArg Prod.fst h)
    have hk := (A.same_iff g k).mp hp
    refine ⟨hk,?_⟩
    have hσ := congrArg Prod.snd h
    simp only [label, ← keyeq hp, decide_eq_decide] at hσ
    have eq := A.sign_mul hk (A.section_ok g)
    rw [← mul_assoc,inv_mul_cancel_right] at eq
    have ha := σ_pm A.unit (A.iso _) (A.section_ok g)
    have hb := σ_pm A.unit (A.iso _) (A.section_ok k)
    rw [← keyeq hp] at hb
    rcases ha with hg | hg
    · rw [hg,mul_one, hσ.mp hg] at eq
      exact eq.symm
    · rcases hb with hb | hb
      · exact (by have h1 := hσ.mpr hb; rw [hg] at h1; exact absurd h1 (by decide))
      · rw [hg,hb, mul_neg_one] at eq
        exact neg_injective eq.symm
  · intro h
    have hp := (A.same_iff g k).mpr h.1
    have eq := A.sign_mul h.1 (A.section_ok g)
    rw [← mul_assoc,inv_mul_cancel_right,h.2,one_mul] at eq
    unfold label
    rw [← hp,← keyeq hp,eq]

abbrev Tags := Set.range A.label
def tag (g : G) : A.Tags := ⟨_,g,rfl⟩
theorem onto : Function.Surjective A.tag := by
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

theorem count : Fintype.card A.Tags ≤ 48 := by
  have h := Fintype.card_le_of_injective (fun x : A.Tags => x.val) Subtype.val_injective
  rwa [Fintype.card_prod,code_size,Fintype.card_bool] at h

theorem coset (g k : G) :
    A.tag g = A.tag k ↔ ∃ t : A.kernel, A.kernel.subtype t * g = k := by
  rw [Subtype.ext_iff]
  change A.label g = A.label k ↔ _
  rw [A.label_iff]
  constructor
  · intro h
    exact ⟨⟨_,h⟩,inv_mul_cancel_right k g⟩
  · rintro ⟨t,rfl⟩
    rw [mul_inv_cancel_right]
    exact t.property

end Action
end
end PairLab.Labels
