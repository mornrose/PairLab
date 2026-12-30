module

public import PairLab.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The four binary labels in the 32-body construction. False means positive. -/
namespace PairLab.Binary
noncomputable section
abbrev Hit (b : ℕ) := Bool × ZMod b
abbrev Code (b : ℕ) := Bool → ZMod b → ℚ
variable {b : ℕ} [NeZero b]

def Balanced (f : Code b) : Prop :=
  (∑ y, f false y) = (∑ y, f true y)

def response (f : Code b) (l : List (Hit b)) (s : Bool) : ℚ :=
  ∑ y : ZMod b, (l.map fun a => f (xor s a.1) (y+a.2)).prod

private def addEquiv (r : ZMod b) : ZMod b ≃ ZMod b where
  toFun x := x + r
  invFun x := x - r
  left_inv x := add_sub_cancel_right x r
  right_inv x := sub_add_cancel x r

theorem private_once (f : Code b) (a : Hit b) (s : Bool) :
    response f [a] s = ∑ y, f (xor s a.1) y := by
  simp only [response, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Equiv.sum_comp (addEquiv a.2) (f (xor s a.1))

theorem short (f : Code b) (hf : Balanced f) (l : List (Hit b)) (hl : l.length < 2) :
    response f l false = response f l true := by
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | cons a' l => simp at hl
    | nil =>
      rw [private_once, private_once]
      rcases a with ⟨d,z⟩
      cases d
      · exact hf
      · exact hf.symm

def oneCode (m : ℕ) : Code m :=
  fun s x => if x = (if s then -1 else 1) then 1 else 0

def twoCode (m : ℕ) : Code m :=
  fun s x =>
    let k : ZMod m := if s then 2 else 1
    (if x = k then 1 else 0) + (if x = -k then 1 else 0)

theorem one_balanced : Balanced (oneCode b) := by
  simp [Balanced, oneCode]

theorem two_balanced : Balanced (twoCode b) := by
  simp [Balanced, twoCode, Finset.sum_add_distrib]

/-- The three common translation bits plus the four pre-existing signs. -/
def translate (f₁ f₂ f₃ f₄ : Bool → ℚ) (a b' c d : Bool) : ℚ :=
  ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
  f₁ (xor a x) * f₂ (xor b' y) * f₃ (xor c z) * f₄ (bit d x y z)

theorem translate_eq (f₁ f₂ f₃ f₄ : Bool → ℚ) (a b' c d : Bool) :
    translate f₁ f₂ f₃ f₄ a b' c d = mix f₁ f₂ f₃ f₄ (bit d a b' c) := by
  cases a <;> cases b' <;> cases c <;> cases d <;>
    simp [translate, mix, bit] <;> ring

structure Record (b₁ b₂ b₃ b₄ : ℕ) where
  first : List (Hit b₁)
  second : List (Hit b₂)
  third : List (Hit b₃)
  fourth : List (Hit b₄)

variable {b₁ b₂ b₃ b₄ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero b₃] [NeZero b₄]

def cost (r : Record b₁ b₂ b₃ b₄) : ℕ :=
  r.first.length + r.second.length + r.third.length + r.fourth.length

def moment (r : Record b₁ b₂ b₃ b₄) : Bool → ℚ :=
  mix (response (oneCode b₁) r.first) (response (oneCode b₂) r.second)
    (response (oneCode b₃) r.third) (response (twoCode b₄) r.fourth)

theorem invisible (r : Record b₁ b₂ b₃ b₄) (hr : cost r < 8) :
    moment r false = moment r true := by
  exact four_costs (short _ one_balanced r.first) (short _ one_balanced r.second)
    (short _ one_balanced r.third) (short _ two_balanced r.fourth) hr

def pairA (m : ℕ) : List (Hit m) := [(false,0),(true,-2)]
def pairB (m : ℕ) : List (Hit m) := [(false,0),(false,2)]
def witness : Record 31 37 41 43 := ⟨pairA 31, pairA 37, pairA 41, pairB 43⟩

theorem witness_cost : cost witness = 8 := rfl

private theorem single_pair {T : Type} [Fintype T] [DecidableEq T]
    (x : T) (f : T → ℚ) : (∑ t : T, (if t = x then 1 else 0) * f t) = f x := by
  simp [ite_mul]

private theorem evalA (n : ℕ) [NeZero n] (s : Bool) :
    response (oneCode n) (pairA n) s =
      if (if s then (-1 : ZMod n) else 1) + -2 =
        (if xor s true then -1 else 1) then 1 else 0 := by
  simp only [response, pairA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, add_zero, oneCode, Bool.xor_false]
  exact single_pair _ _

theorem witness_values :
    moment witness false = 1 ∧ moment witness true = 0 := by
  have d (s : Bool) :
      response (twoCode 43) (pairB 43) s = if s then 0 else 1 := by
    cases s <;>
      simp [response, twoCode, pairB, add_mul, Finset.sum_add_distrib, ite_mul]
      <;> norm_num <;> simp +decide
  simp only [moment, witness, mix, Fintype.sum_bool, bit, evalA, d]
  norm_num
  simp +decide
end
end PairLab.Binary
