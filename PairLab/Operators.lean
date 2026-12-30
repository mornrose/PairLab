module

public import PairLab.Twist
public import PairLab.ActionVars
public import PairLab.ChartBuild
public import PairLab.Independence
public import PairLab.GroupLift
public import PairLab.Triangular

@[expose] public section

/-!
The two regular actions in exponential coordinates. Right translations
give a commutant with polynomial reduction. Left translations supply its
coordinate lifts, as well as a faithful group-ring map.
-/
namespace PairLab.Operators
open Scaled Analytic
open Ramified (S π)
open scoped Classical
noncomputable section

variable {A : Type} [CommRing A] [Algebra S A] (C : Chart ι S A π)

def L (x : ι → S) : Op A := C.twisted (form C x) (leftSub C x)
def R (y : ι → S) : Op A := C.twisted (form C y) (rightSub C y)

theorem L_one (a : A) : L C 0 a = a := by
  rw [L, C.twist_apply, form_zero, C.exp_zero, left_one, AlgHom.id_apply, one_mul]

theorem L_mul (x y : ι → S) (a : A) : L C x (L C y a) = L C (star x y) a := by
  simp only [L,C.twist_prod,left_form,left_mul]
  rfl

theorem commutes (x y : ι → S) (a : A) :
    L C x (R C y a) = R C y (L C x a) := by
  simp only [L,R,C.twist_prod,left_form,right_form,left_right]

def right : Right ι A (param A) where
  act i := R C (Pi.single i 1)
  respect _ := C.twist_respect _ _

def regular (x : ι → S) : (right C).alg :=
  ⟨L C x,C.twist_respect _ _,fun _ => commutes C x _⟩

theorem right_first (i : ι) : C.Tangent i 9 ((right C).act i) := by
  change C.Tangent i 9 (R C (Pi.single i 1))
  rw [R, form_single]
  exact C.twist_tangent _ (right_var _ _)

theorem left_first (i : ι) :
    C.Tangent i 9 (regular C (Pi.single i 1)).val := by
  change C.Tangent i 9 (L C (Pi.single i 1))
  rw [L, form_single]
  exact C.twist_tangent _ (left_var _ _)

theorem operators_embed :
    ∃ (D : Type) (_ : DivisionRing D) (e : (right C).alg →+* D), Function.Injective e :=
  C.embedding (right C) (s := fun _ => 9) (right_first C)
    (fun i => ⟨regular C (Pi.single i 1),9,left_first C i⟩)

def atOne : (right C).alg →+ A where
  toFun f := f.val 1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem atOne_regular (x : ι → S) : atOne C (regular C x) = C.exp (form C x) := by
  change L C x 1 = _
  rw [L, C.twist_apply,map_one,mul_one]

def translate (i : ι) : A →ₐ[S] A :=
  C.subst (fun j => C.X j + if j = i then 1 else 0)

theorem translate_form (i : ι) (x : ι → S) :
    translate C i (form C x) = algebraMap S A (x i) + form C x := by
  simp only [form, translate, map_sum, map_mul, AlgHom.commutes, C.subst_X, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [add_comm]
  simp

variable {H : Type} [Group H] (f : H →* Scaled.Mat) (upper : Upper f)

def action : H →* (right C).alg where
  toFun g := regular C (x f upper g)
  map_one' := by
    rw [x_one]
    exact (right C).ext (L_one C)
  map_mul' g h := by
    rw [x_star]
    exact (right C).ext (fun a => (L_mul C _ _ a).symm)

def eigen (i : ι) (g : H) := C.exp (algebraMap S A (x f upper g i))

theorem action_at (g : H) :
    atOne C (action C f upper g) = C.exp (form C (x f upper g)) :=
  atOne_regular _ _

theorem eig (i : ι) (g : H) :
    translate C i (atOne C (action C f upper g)) =
      eigen C f upper i g * atOne C (action C f upper g) := by
  rw [action_at, C.exp_map,translate_form,C.exp_add,eigen]

theorem eigen_fixed (i j : ι) (g : H) :
    translate C i (eigen C f upper j g) = eigen C f upper j g := by
  rw [eigen,C.exp_map,AlgHom.commutes]

theorem eigen_separates (hf : Function.Injective f) (g h : H) (ne : g ≠ h) :
    ∃ i, eigen C f upper i g ≠ eigen C f upper i h := by
  by_contra! same
  exact ne (x_injective f upper hf (funext fun i =>
    C.coeff_inj (C.exp_injective (same i))))

theorem integral_independent (hf : Function.Injective f) (c : H →₀ ℤ)
    (hc : c.sum (fun g n => n • action C f upper g) = 0) : c = 0 := by
  let _ := C.domain
  let _ := C.characteristic
  have nz (g : H) : atOne C (action C f upper g) ≠ 0 := by
    rw [action_at]; exact C.exp_ne _
  exact Independence.independent (action C f upper) (atOne C) nz
    (fun i => (translate C i).toRingHom) (eigen C f upper)
    (eig C f upper) (eigen_separates C f upper hf) (eigen_fixed C f upper) c hc

/-- A rational group algebra of any subgroup of the integral upper
unitriangular preimage at 5 has a faithful division-ring representation. -/
theorem embed_upper (hf : Function.Injective f) (hu : Upper f) :
    ∃ (D : Type) (_ : DivisionRing D) (e : MonoidAlgebra ℚ H →+* D),
      Function.Injective e := by
  obtain ⟨A',ca,alg,⟨chart⟩⟩ := chart_exists ι S π Ramified.pi_ne_zero Ramified.q
    Ramified.q_surjective Ramified.q_eq_zero_iff Ramified.separated
  obtain ⟨D,d,j,hj⟩ := operators_embed chart
  obtain ⟨e,he,_⟩ := GroupLift.lift (action chart f hu) (integral_independent chart f hu hf) j hj
  exact ⟨D,d,e,he⟩

/-- This is precisely the congruence condition supplied by Index.index48.
The input group need not be closed or finitely generated. -/
theorem embed (hf : Function.Injective f)
    (pow : ∀ g, (FiveForm.residue.mapMatrix (f g))^25 = 1) :
    ∃ (D : Type) (_ : DivisionRing D) (e : MonoidAlgebra ℚ H →+* D),
      Function.Injective e := by
  obtain ⟨g,inj,up⟩ := Triangular.scaled f hf pow
  exact embed_upper g inj up

theorem subgroup {G : Type} [Group G] (A : G →* Scaled.Mat)
    (faith : Function.Injective A) (K : Subgroup G)
    (pow : ∀ g ∈ K, (FiveForm.residue.mapMatrix (A g))^25 = 1) :
    ∃ (D : Type) (_ : DivisionRing D) (e : MonoidAlgebra ℚ K →+* D),
      Function.Injective e := by
  obtain ⟨g,inj,up⟩ := Triangular.scaled_subgroup A faith K pow
  exact embed_upper g inj up

end
end PairLab.Operators
