module

public import PairLab.Chart
public import PairLab.Principal
public import Mathlib.Algebra.Group.End
public import Mathlib.RingTheory.MvPolynomial.Ideal
@[expose] public section

/-! Integral operators commuting with a family of right translations.
The red algebra will be detected just by the image of 1. -/
namespace PairLab.Analytic
open scoped Classical
noncomputable section
variable {ι S A : Type} [CommRing S] [CommRing A] [Algebra S A] {r : S}

abbrev Op (A : Type) [CommRing A] := AddMonoid.End A

def scalar (a : A) : Op A := AddMonoidHom.mulLeft a

theorem pow_reg {p : A} (h : Complete p) (n : ℕ) {x y : A}
    (he : p^n * x = p^n * y) : x = y := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc] at he
    exact ih (sub_eq_zero.mp (h.reg _ (by rw [mul_sub,he,sub_self])))

def Respects (p : A) (f : Op A) := ∀ x, f (p*x) = p*f x

theorem respects_pow {p : A} {f : Op A} (h : Respects p f) (n : ℕ) (x : A) :
    f (p^n * x) = p^n * f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,h _,ih,mul_assoc]

theorem respects_dvd {p : A} {f : Op A} (h : Respects p f) {n : ℕ} {x : A}
    (hx : p^n ∣ x) : p^n ∣ f x := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,respects_pow h n y⟩

structure Right (ι A : Type) [CommRing A] (p : A) where
  act : ι → Op A
  respect : ∀ i, Respects p (act i)

namespace Right
variable {p : A} (W : Right ι A p)

def alg : Subring (Op A) where
  carrier := {f | Respects p f ∧ ∀ i x, f (W.act i x) = W.act i (f x)}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  zero_mem' := ⟨fun x => (mul_zero p).symm,fun i x => (map_zero _).symm⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun x => by change f _ + g _ = p * (f x + g x); rw [hf.1,hg.1,mul_add],
      fun i x => by change f _ + g _ = W.act i (f x + g x); rw [hf.2,hg.2,map_add]⟩
  neg_mem' := by
    intro f hf
    exact ⟨fun x => by change -(f _) = p * -f x; rw [hf.1,mul_neg],
      fun i x => by change -(f _) = W.act i (-f x); rw [hf.2,map_neg]⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun x => by change f (g _) = p * f (g x); rw [hg.1,hf.1],
      fun i x => by change f (g _) = W.act i (f (g x)); rw [hg.2,hf.2]⟩

def param : W.alg :=
  ⟨scalar p,fun _ => rfl, fun i x => (W.respect i x).symm⟩

theorem ext {f g : W.alg} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

theorem center (f : W.alg) : W.param * f = f * W.param :=
  W.ext fun x => (f.property.1 x).symm

theorem scale (n : ℕ) (f : W.alg) (x : A) :
    (W.param^n * f).val x = p^n * f.val x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    change p * ((W.param^n * f).val x) = _
    rw [ih,pow_succ',mul_assoc]

theorem reg (h : Complete p) (f : W.alg) (he : W.param * f = 0) : f = 0 :=
  W.ext fun x => h.reg (f.val x) (congrArg (fun a : W.alg => a.val x) he)

theorem sep (h : Complete p) (f : W.alg) (hf : ∀ n : ℕ, ∃ g, f = W.param^n * g) :
    f = 0 := by
  apply W.ext
  intro x
  apply h.sep (f.val x)
  intro n
  obtain ⟨g,hg⟩ := hf n
  exact ⟨g.val x, by rw [hg, W.scale]⟩

theorem divide (h : Complete p) (n : ℕ) (f : W.alg) (hd : ∀ x, p^n ∣ f.val x) :
    ∃ g : W.alg, f = W.param^n * g := by
  choose u hu using hd
  let g : Op A := {
    toFun := u
    map_zero' := pow_reg h n (by rw [← hu,map_zero,mul_zero])
    map_add' := fun x y => pow_reg h n (by rw [← hu,map_add,hu x,hu y,mul_add]) }
  have hg : g ∈ W.alg := by
    refine ⟨fun x => pow_reg h n ?_,fun i x => pow_reg h n ?_⟩
    · change p^n * u (p*x) = p^n * (p * u x)
      rw [← hu, f.property.1, hu, mul_left_comm p]
    · change p^n * u (W.act i x) = p^n * W.act i (u x)
      rw [← hu, f.property.2, hu, respects_pow (W.respect i)]
  refine ⟨⟨g,hg⟩,W.ext fun x => ?_⟩
  rw [W.scale]
  exact hu x

private theorem eq_lim (h : Complete p) {u : ℕ → A} {x y : A}
    (hx : ∀ n : ℕ, p^n ∣ x-u n) (hy : ∀ n : ℕ, p^n ∣ y-u n) : x=y := by
  refine sub_eq_zero.mp (h.sep _ (fun n => ?_))
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hx n) (hy n)

theorem complete (h : Complete p) (f : ℕ → W.alg)
    (hf : ∀ n : ℕ, ∃ g, f (n+1) - f n = W.param^n * g) :
    ∃ t, ∀ n : ℕ, ∃ g, t - f n = W.param^n * g := by
  have c (x : A) (n : ℕ) : p^n ∣ (f (n+1)).val x - (f n).val x := by
    obtain ⟨g,hg⟩ := hf n
    change p^n ∣ (f (n+1) - f n).val x
    exact ⟨_,by rw [hg,W.scale]⟩
  choose t ht using fun x => h.complete (fun n => (f n).val x) (c x)
  have zero : t 0 = 0 := eq_lim h (ht 0) (by simp)
  have add (x y : A) : t (x+y) = t x + t y := by
    apply eq_lim h (ht (x+y))
    intro n
    rw [map_add,add_sub_add_comm]
    exact dvd_add (ht x n) (ht y n)
  let T : Op A := ⟨⟨t,zero⟩,add⟩
  have mem : T ∈ W.alg := by
    constructor
    · intro x
      apply eq_lim h (ht (p*x))
      intro n
      rw [(f n).property.1,← mul_sub]
      exact dvd_mul_of_dvd_right (ht x n) _
    · intro i x
      apply eq_lim h (ht (W.act i x))
      intro n
      rw [(f n).property.2,← map_sub]
      exact respects_dvd (W.respect i) (ht x n)
  exact ⟨⟨T,mem⟩,fun n => W.divide h n _ (fun x => ht x n)⟩

end Right

namespace Chart
variable (C : Chart ι S A r)

variable (W : Right ι A (algebraMap S A r))

/-- An integral operator of order s with prescribed first term X i. -/
def Tangent (i : ι) (s : ℕ) (f : Op A) :=
  ∀ x, (algebraMap S A r)^(s+1) ∣ f x - x - (algebraMap S A r)^s * (C.X i * x)

theorem residue_congr {f : Op A} (h : Respects (algebraMap S A r) f)
    {x y : A} (e : C.red x = C.red y) : C.red (f x) = C.red (f y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,C.ker]
  obtain ⟨z,hz⟩ := (C.ker (x-y)).mp (by rw [map_sub,e,sub_self])
  rw [hz,h _]
  exact dvd_mul_right .. 

theorem red_congr (x y : A) :
    C.red x = C.red y ↔ algebraMap S A r ∣ x - y := by
  rw [← C.ker,map_sub,sub_eq_zero]

theorem red_mul {s : ι → ℕ} (first : ∀ i, C.Tangent i (s i) (W.act i))
    (f : W.alg) (i : ι) (x : A) :
    C.red (f.val (C.X i * x)) = MvPolynomial.X i * C.red (f.val x) := by
  let a := algebraMap S A r
  have left : a^(s i+1) ∣ W.act i (f.val x) - f.val x - a^(s i) * f.val (C.X i * x) := by
    have h := respects_dvd f.property.1 (first i x)
    rw [map_sub,map_sub,f.property.2,respects_pow f.property.1] at h
    exact h
  have right := first i (f.val x)
  have h := dvd_sub right left
  rw [sub_sub_sub_cancel_left, ← mul_sub, pow_succ] at h
  obtain ⟨u,hu⟩ := h
  rw [mul_assoc] at hu
  have he := pow_reg C.ready (s i) hu
  have red := (C.red_congr _ _).mpr ⟨u,he⟩
  rwa [map_mul C.red (C.X i), C.variable_red] at red

variable {s : ι → ℕ} (first : ∀ i, C.Tangent i (s i) (W.act i))
open MvPolynomial
include first in
theorem residue (f : W.alg) (x : A) :
    C.red (f.val x) = C.red (f.val 1) * C.red x := by
  suffices ∀ p : Residue ι, ∀ y : A, C.red y = p → C.red (f.val y) = C.red (f.val 1) * p
    from this _ x rfl
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro y hy
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast] at hy ⊢
    rw [C.residue_congr f.property.1 (hy.trans (map_natCast C.red n).symm),
      ← nsmul_one, map_nsmul, map_nsmul, nsmul_eq_mul, mul_comm]
  | add p q hp hq =>
    intro y hy
    obtain ⟨a,ha⟩ := C.onto p
    obtain ⟨b,hb⟩ := C.onto q
    have h : C.red y = C.red (a+b) := by rw [map_add,ha,hb,hy]
    rw [C.residue_congr f.property.1 h,map_add,map_add,hp a ha,hq b hb,mul_add]
  | mul_X p i hp =>
    intro y hy
    obtain ⟨a,ha⟩ := C.onto p
    have h : C.red y = C.red (C.X i*a) := by rw [map_mul,C.variable_red,ha,mul_comm,hy]
    rw [C.residue_congr f.property.1 h,C.red_mul W first,hp a ha,mul_left_comm,mul_comm (MvPolynomial.X i)]

def symbol (first : ∀ i, C.Tangent i (s i) (W.act i)) : W.alg →+* Residue ι where
  toFun f := C.red (f.val 1)
  map_one' := C.red.map_one
  map_mul' f g := C.residue W first f (g.val 1)
  map_zero' := C.red.map_zero
  map_add' _ _ := C.red.map_add _ _

include first

theorem symbol_kernel (f : W.alg) :
    C.symbol W first f = 0 ↔ ∃ g, f = W.param * g := by
  constructor
  · intro h
    have h0 : C.red (f.val 1) = 0 := h
    have div (x : A) : algebraMap S A r ^ 1 ∣ f.val x := by
      rw [pow_one,← C.ker,C.residue W first,h0,zero_mul]
    simpa only [pow_one] using W.divide C.ready 1 f div
  · rintro ⟨g,rfl⟩
    exact (C.ker _).mpr (dvd_mul_right _ (g.val 1))

theorem symbol_lift (i : ι) (f : W.alg) (k : ℕ) (h : C.Tangent i k f.val) :
    ∃ g : W.alg, C.symbol W first g = MvPolynomial.X i := by
  let p := algebraMap S A r
  have hd (x : A) : p^k ∣ (f-1).val x := by
    change p^k ∣ f.val x - x
    exact (dvd_sub_left (dvd_mul_right _ (C.X i*x))).mp
      ((pow_dvd_pow p (Nat.le_succ k)).trans (h x))
  obtain ⟨g,hg⟩ := W.divide C.ready k (f-1) hd
  have hv := h 1
  rw [mul_one] at hv
  change p^(k+1) ∣ (f-1).val 1 - p^k * C.X i at hv
  rw [hg,W.scale,← mul_sub,pow_succ] at hv
  obtain ⟨a,ha⟩ := hv
  rw [mul_assoc] at ha
  have eq := pow_reg C.ready k ha
  exact ⟨g, ((C.red_congr _ _).mpr ⟨a,eq⟩).trans (C.variable_red i)⟩

theorem symbol_surjective (lift : ∀ i, ∃ (f : W.alg) (k : ℕ), C.Tangent i k f.val) :
    Function.Surjective (C.symbol W first) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective c
    exact ⟨n,by rw [map_natCast,map_natCast]⟩
  | add p q hp hq =>
    obtain ⟨f,rfl⟩ := hp
    obtain ⟨g,rfl⟩ := hq
    exact ⟨f+g,map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨a,k,ha⟩ := lift i
    obtain ⟨g,hg⟩ := C.symbol_lift W first i a k ha
    exact ⟨f*g,by rw [map_mul,hf,hg]⟩

theorem embedding [Finite ι] (lift : ∀ i, ∃ (f : W.alg) (k : ℕ), C.Tangent i k f.val) :
    ∃ (D : Type) (_ : DivisionRing D) (e : W.alg →+* D), Function.Injective e := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact Principal.embed W.param W.center (W.reg C.ready) (C.symbol W first)
    (C.symbol_surjective W first lift) (C.symbol_kernel W first)
    (W.sep C.ready) (W.complete C.ready)

end Chart
end
end PairLab.Analytic
