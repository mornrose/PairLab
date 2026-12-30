module

public import PairLab.Chart
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
Complete the polynomial ring in the coefficient parameter. Substitution
extends from polynomials because it preserves powers of that parameter.
The coefficient ring itself need only be separated.
-/
namespace PairLab.Analytic
open scoped Classical
noncomputable section

namespace Powers
variable {R : Type} [CommRing R] (r : R)

abbrev I := Ideal.span ({r} : Set R)
abbrev Hat := AdicCompletion (I r) R
abbrev incl : R →+* Hat r := algebraMap R (Hat r)

theorem fg : (I r).FG := Submodule.fg_span_singleton _

theorem pow_mem (n : ℕ) (x : Hat r) :
    x ∈ (I r ^ n • ⊤ : Submodule R (Hat r)) ↔ incl r r ^ n ∣ x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Algebra.smul_def, map_pow, incl]
  exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩

theorem eval_zero (n : ℕ) (x : Hat r) :
    AdicCompletion.eval (I r) R n x = 0 ↔ incl r r ^ n ∣ x := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval (fg r), pow_mem]

theorem reflect_dvd (n : ℕ) (y : R) : incl r r ^ n ∣ incl r y ↔ r ^ n ∣ y := by
  rw [← eval_zero]
  change AdicCompletion.eval (I r) R n (AdicCompletion.of (I r) R y) = 0 ↔ _
  rw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change y ∈ (I r ^ n * ⊤ : Ideal R) ↔ _
  rw [Ideal.mul_top, I, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem dense (x : Hat r) (n : ℕ) : ∃ p : R, incl r r ^ n ∣ x - incl r p := by
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (I r) R n x)
  refine ⟨p, ?_⟩
  rw [← eval_zero, map_sub, sub_eq_zero]
  change _ = AdicCompletion.eval (I r) R n (AdicCompletion.of (I r) R p)
  rw [AdicCompletion.eval_of, hp]

theorem separated (x : Hat r) (hx : ∀ n : ℕ, incl r r ^ n ∣ x) : x = 0 := by
  apply Subtype.ext
  funext n
  exact (eval_zero r n x).mpr (hx n)

theorem incl_inj (sep : ∀ x, (∀ n : ℕ, r ^ n ∣ x) → x = 0) :
    Function.Injective (incl r) := by
  intro x y h
  apply sub_eq_zero.mp
  apply sep
  intro n
  rw [← reflect_dvd, map_sub, h, sub_self]
  exact dvd_zero _

theorem regular [IsDomain R] (hr : r ≠ 0) (x : Hat r) (hx : incl r r * x = 0) : x = 0 := by
  apply separated r x
  intro n
  obtain ⟨p, hp⟩ := dense r x (n+1)
  have hm := dvd_mul_of_dvd_right hp (incl r r)
  rw [mul_sub, hx, zero_sub, dvd_neg, ← map_mul, reflect_dvd, pow_succ'] at hm
  have hd := (mul_dvd_mul_iff_left hr).mp hm
  have hs := (pow_dvd_pow (incl r r) (Nat.le_succ n)).trans hp
  simpa only [sub_add_cancel] using dvd_add hs ((reflect_dvd r n p).mpr hd)

theorem complete (u : ℕ → Hat r)
    (hu : ∀ n : ℕ, incl r r ^ n ∣ u (n+1) - u n) :
    ∃ x, ∀ n : ℕ, incl r r ^ n ∣ x - u n := by
  have h : ∀ m n : ℕ, m ≤ n → incl r r ^ m ∣ u n - u m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ n hmn ih =>
      simpa only [sub_add_sub_cancel] using
        dvd_add ((pow_dvd_pow (incl r r) hmn).trans (hu n)) ih
  have hc : IsAdicComplete (I r) (Hat r) := AdicCompletion.isAdicComplete (fg r)
  obtain ⟨x, hx⟩ := hc.prec' u (by
    intro m n hmn
    rw [SModEq.sub_mem, pow_mem, dvd_sub_comm]
    exact h m n hmn)
  exact ⟨x, fun n => (pow_mem r _ _).mp (SModEq.sub_mem.mp (hx n).symm)⟩

theorem ready [IsDomain R] (hr : r ≠ 0) : Complete (incl r r) :=
  ⟨regular r hr, separated r, complete r⟩

theorem reduction {T : Type} [CommRing T] (f : R →+* T)
    (onto : Function.Surjective f) (ker : ∀ x, f x = 0 ↔ r ∣ x) :
    ∃ g : Hat r →+* T, (∀ p, g (incl r p) = f p) ∧ Function.Surjective g ∧
      ∀ x, g x = 0 ↔ incl r r ∣ x := by
  have hm : ∀ p ∈ I r, f p = 0 := fun p hp =>
    (ker p).mpr (Ideal.mem_span_singleton.mp hp)
  let g := (Ideal.Quotient.lift (I r) f hm).comp (AdicCompletion.evalOneₐ (I r)).toRingHom
  have hg (p : R) : g (incl r p) = f p := rfl
  refine ⟨g, hg, ?_, ?_⟩
  · intro t
    obtain ⟨p, rfl⟩ := onto t
    exact ⟨_, hg p⟩
  intro x
  obtain ⟨p, hp⟩ := dense r x 1
  rw [pow_one] at hp
  have hz : g (incl r r) = 0 := (hg r).trans ((ker r).mpr dvd_rfl)
  have he : g x = f p := by
    obtain ⟨y, hy⟩ := hp
    rw [← hg, ← sub_eq_zero, ← map_sub, hy, map_mul, hz, zero_mul]
  have h := reflect_dvd r 1 p
  rw [pow_one, pow_one] at h
  rw [he, ker, ← h]
  exact ⟨fun h => by simpa only [sub_add_cancel] using dvd_add hp h,
    fun h => by simpa only [sub_sub_cancel] using dvd_sub h hp⟩

section Congruences
variable {A : Type} [CommRing A] {a b x y z t : A}

private theorem diff (h : t ∣ x - y) (h' : t ∣ x - z) : t ∣ y - z := by
  simpa only [sub_sub_sub_cancel_left] using dvd_sub h' h

private theorem plus (h : t ∣ x - a) (h' : t ∣ y - b) : t ∣ (x + y) - (a + b) := by
  rw [show x + y - (a + b) = x - a + (y - b) by abel]
  exact dvd_add h h'

private theorem times (h : t ∣ x - a) (h' : t ∣ y - b) : t ∣ x * y - a * b := by
  rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

end Congruences

/-- A ring homomorphism on the dense ring fixing the parameter sends
compatible approximations to compatible approximations. -/
theorem extend (f : R →+* Hat r) (hf : f r = incl r r) :
    ∃ g : Hat r →+* Hat r, ∀ p, g (incl r p) = f p := by
  have carry {n : ℕ} {p q : R} (h : incl r r ^ n ∣ incl r p - incl r q) :
      incl r r ^ n ∣ f p - f q := by
    rw [← map_sub, reflect_dvd] at h
    rw [← map_sub, ← hf, ← map_pow]
    exact map_dvd f h
  have extend_one (x : Hat r) : ∃ y : Hat r, ∀ (n : ℕ) (p : R),
      incl r r ^ n ∣ x - incl r p → incl r r ^ n ∣ y - f p := by
    choose u hu using dense r x
    obtain ⟨y, hy⟩ := complete r (fun n => f (u n)) (fun n =>
      carry (diff ((pow_dvd_pow (incl r r) (Nat.le_succ n)).trans (hu (n+1))) (hu n)))
    refine ⟨y, fun n p hp => ?_⟩
    exact diff (dvd_sub_comm.mpr (hy n)) (carry (diff (hu n) hp))
  choose g hg using extend_one
  have unique (x y : Hat r) (h : ∀ n : ℕ, ∃ p : R, incl r r ^ n ∣ x - incl r p ∧
      incl r r ^ n ∣ y - f p) : g x = y := by
    apply sub_eq_zero.mp
    apply separated r
    intro n
    obtain ⟨p, hp, hy⟩ := h n
    exact diff (dvd_sub_comm.mpr (hg x n p hp)) (dvd_sub_comm.mpr hy)
  have ext (p : R) : g (incl r p) = f p :=
    unique _ _ fun _ => ⟨p, by rw [sub_self]; exact dvd_zero _, by rw [sub_self]; exact dvd_zero _⟩
  let G : Hat r →+* Hat r := {
    toFun := g
    map_zero' := by simpa only [map_zero] using ext 0
    map_one' := by simpa only [map_one] using ext 1
    map_add' := by
      intro x y
      apply unique
      intro n
      obtain ⟨p, hp⟩ := dense r x n
      obtain ⟨q, hq⟩ := dense r y n
      exact ⟨p + q, by rw [map_add]; exact plus hp hq,
        by rw [map_add]; exact plus (hg x n p hp) (hg y n q hq)⟩
    map_mul' := by
      intro x y
      apply unique
      intro n
      obtain ⟨p, hp⟩ := dense r x n
      obtain ⟨q, hq⟩ := dense r y n
      exact ⟨p * q, by rw [map_mul]; exact times hp hq,
        by rw [map_mul]; exact times (hg x n p hp) (hg y n q hq)⟩ }
  exact ⟨G, ext⟩

theorem hom_ext (f g : Hat r →+* Hat r)
    (fr : f (incl r r) = incl r r) (gr : g (incl r r) = incl r r)
    (h : ∀ p, f (incl r p) = g (incl r p)) : f = g := by
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply separated r
  intro n
  obtain ⟨p, hp⟩ := dense r x n
  have hf := map_dvd f hp
  have hg := map_dvd g hp
  rw [map_pow, fr, map_sub, h] at hf
  rw [map_pow, gr, map_sub] at hg
  exact diff (dvd_sub_comm.mpr hf) (dvd_sub_comm.mpr hg)

end Powers

section Polynomial
open MvPolynomial Powers
variable (ι : Type) {S : Type} [CommRing S] (r : S)

abbrev PolyHat := Hat (C r : MvPolynomial ι S)

def inclusion : MvPolynomial ι S →ₐ[S] PolyHat ι r where
  toRingHom := incl (C r)
  commutes' _ := rfl

theorem poly_inj (sep : ∀ x, (∀ n : ℕ, r ^ n ∣ x) → x = 0) :
    Function.Injective (inclusion ι r) := by
  apply incl_inj (C r : MvPolynomial ι S)
  intro p hp
  ext d
  change p.coeff d = 0
  apply sep
  intro n
  exact (C_dvd_iff_dvd_coeff (r^n) p).mp (by rw [map_pow]; exact hp n) d

theorem substitute (v : ι → PolyHat ι r) :
    ∃ g : PolyHat ι r →ₐ[S] PolyHat ι r, ∀ i, g (inclusion ι r (X i)) = v i := by
  let f : MvPolynomial ι S →ₐ[S] PolyHat ι r := aeval v
  have hf : f.toRingHom (C r) = incl (C r) (C r) := aeval_C v r
  obtain ⟨g, hg⟩ := Powers.extend (C r) f.toRingHom hf
  have commutes (s : S) : g (algebraMap S (PolyHat ι r) s) =
      algebraMap S (PolyHat ι r) s := (hg (C s)).trans (aeval_C v s)
  exact ⟨{ toRingHom := g, commutes' := commutes },
    fun i => (hg (X i)).trans (aeval_X v i)⟩

theorem ext_subst (f g : PolyHat ι r →ₐ[S] PolyHat ι r)
    (h : ∀ i, f (inclusion ι r (X i)) = g (inclusion ι r (X i))) : f = g := by
  have eq : f.comp (inclusion ι r) = g.comp (inclusion ι r) := by
    ext i : 1
    exact h i
  have hring := Powers.hom_ext (C r : MvPolynomial ι S) f.toRingHom g.toRingHom
    (f.commutes r) (g.commutes r) (fun p => DFunLike.congr_fun eq p)
  exact AlgHom.ext fun x => DFunLike.congr_fun hring x

end Polynomial

open MvPolynomial in
/-- The coefficient-parameter completion provides the chart on any set
of variables, including infinitely many variables. -/
theorem chart_exists (ι S : Type) [CommRing S] [IsDomain S] [CharZero S]
    (r : S) (ne : r ≠ 0) (red : S →+* ZMod 5) (onto : Function.Surjective red)
    (ker : ∀ x, red x = 0 ↔ r ∣ x)
    (sep : ∀ x, (∀ n : ℕ, r ^ n ∣ x) → x = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A), Nonempty (Chart ι S A r) := by
  obtain ⟨g, hg, gon, gker⟩ := Powers.reduction (C r : MvPolynomial ι S)
    (MvPolynomial.map red) (MvPolynomial.map_surjective red onto)
    (fun p => (C_dvd_iff_map_hom_eq_zero red r ker p).symm)
  choose sub hsub using substitute ι r
  refine ⟨PolyHat ι r, inferInstance, inferInstance, ⟨{
    X := inclusion ι r ∘ X
    coeff_inj := (poly_inj ι r sep).comp (C_injective ι S)
    ready := Powers.ready (C r : MvPolynomial ι S) (C_ne_zero.mpr ne)
    red := g
    variable_red := fun i => (hg (X i)).trans (map_X red i)
    onto := gon
    ker := gker
    subst := sub
    subst_X := hsub
    ext := ext_subst ι r
    dense := ?_ }⟩⟩
  intro x n
  rw [← aeval_unique]
  exact Powers.dense (C r : MvPolynomial ι S) x n

end
end PairLab.Analytic
