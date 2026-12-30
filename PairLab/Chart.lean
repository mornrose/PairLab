module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PairLab.Analytic
noncomputable section

/-- A separated complete commutative ring with regular parameter r. -/
structure Complete {A : Type} [CommRing A] (r : A) : Prop where
  reg : ∀ x, r*x = 0 → x = 0
  sep : ∀ x, (∀ n : ℕ, r^n ∣ x) → x = 0
  complete : ∀ u : ℕ → A, (∀ n : ℕ, r^n ∣ u (n+1) - u n) →
    ∃ x, ∀ n : ℕ, r^n ∣ x - u n

abbrev Residue (ι : Type) := MvPolynomial ι (ZMod 5)

/-- Completion of the polynomial algebra in the coefficient parameter. -/
structure Chart (ι S A : Type) [CommRing S] [CommRing A] [Algebra S A] (r : S) where
  X : ι → A
  coeff_inj : Function.Injective (algebraMap S A)
  ready : Complete (algebraMap S A r)
  red : A →+* Residue ι
  variable_red : ∀ i, red (X i) = MvPolynomial.X i
  onto : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ algebraMap S A r ∣ x
  subst : (ι → A) → A →ₐ[S] A
  subst_X : ∀ (v : ι → A) i, subst v (X i) = v i
  ext : ∀ f g : A →ₐ[S] A, (∀ i, f (X i) = g (X i)) → f = g
  dense : ∀ x (n : ℕ), ∃ p : MvPolynomial ι S,
    algebraMap S A r ^ n ∣ x - MvPolynomial.aeval X p

end
end PairLab.Analytic
