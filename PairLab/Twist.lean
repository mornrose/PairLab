module
public import PairLab.IntegralExp
@[expose] public section

namespace PairLab.Analytic
open Ramified
noncomputable section

namespace Chart
variable {ι A : Type} [CommRing A] [Algebra S A] (C : Chart ι S A π)

theorem alg_preserves (φ : A →ₐ[S] A) {k : ℕ} {a : A} (h : param A ^ k ∣ a) :
    param A ^ k ∣ φ a := by
  simpa only [param, map_pow, AlgHom.commutes] using map_dvd φ h

theorem congruence {φ : A →ₐ[S] A} {k : ℕ}
    (h : ∀ i, param A ^ k ∣ φ (C.X i) - C.X i) (a : A) :
    param A ^ k ∣ φ a - a := by
  let e : MvPolynomial ι S →ₐ[S] A := MvPolynomial.aeval C.X
  have hp (P : MvPolynomial ι S) : param A ^ k ∣ φ (e P) - e P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q h1 h2 =>
      rw [map_add,map_add,add_sub_add_comm]
      exact dvd_add h1 h2
    | mul_X p i ih =>
      rw [map_mul,map_mul,show e (MvPolynomial.X i) = C.X i from MvPolynomial.aeval_X _ _]
      have hd := dvd_add (dvd_mul_of_dvd_right (h i) (φ (e p))) (dvd_mul_of_dvd_left ih (C.X i))
      convert hd using 1
      ring
  obtain ⟨P,hP⟩ := C.dense a k
  have hd := alg_preserves φ hP
  change param A ^ k ∣ φ (a - e P) at hd
  rw [map_sub] at hd
  convert dvd_sub (dvd_add hd (hp P)) (show param A ^ k ∣ a - e P from hP) using 1
  ring

def twisted (x : A) (φ : A →ₐ[S] A) : Op A :=
  (AddMonoidHom.mulLeft (C.exp x)).comp φ.toRingHom.toAddMonoidHom

theorem twist_apply (x : A) (φ : A →ₐ[S] A) (a : A) :
    C.twisted x φ a = C.exp x * φ a := rfl

theorem twist_respect (x : A) (φ : A →ₐ[S] A) : Respects (param A) (C.twisted x φ) := by
  intro a
  rw [twist_apply,twist_apply,map_mul]
  unfold param
  rw [AlgHom.commutes,mul_left_comm]

theorem twist_tangent (i : ι) {φ : A →ₐ[S] A}
    (h : ∀ j, param A ^ 10 ∣ φ (C.X j) - C.X j) :
    C.Tangent i 9 (C.twisted (C.X i) φ) := by
  intro x
  rw [twist_apply]
  have h1 := dvd_mul_of_dvd_left (C.exp_first (C.X i)) x
  have h2 := dvd_mul_of_dvd_right (C.congruence h x) (C.exp (C.X i))
  change param A^10 ∣ _
  convert dvd_add h1 h2 using 1
  ring

theorem twist_prod (x y : A) (φ ψ : A →ₐ[S] A) (a : A) :
    C.twisted x φ (C.twisted y ψ a) = C.exp (x + φ y) * (φ.comp ψ) a := by
  rw [C.twist_apply, C.twist_apply, map_mul,C.exp_map, C.exp_add, AlgHom.comp_apply,mul_assoc]

end Chart
end
end PairLab.Analytic
