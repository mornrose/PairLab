module

public import PairLab.Attainment
public import PairLab.Capacity
public import PairLab.Crowding
public import PairLab.Directed
public import PairLab.FrameMatrix

@[expose] public section

/-! Scope of the finite-window reduction. The scheme and the table are
constructed. Realizing the geometric conditions for arbitrary physical
configurations is a separate obligation. -/
namespace PairLab.Verified
open Geometry Periodic Certificate Assembled MvPolynomial WindowInputs
open scoped Classical
noncomputable section

variable {B I G W : Type} [Fintype B] [Fintype I] [Group G] [DistribMulAction G Space]
    {a : B → Space} {p : I → G} {x : I → Space} {n : ℕ}
    {o : Degree.Orientation Space Space W}
    {r : Prepared a p x n (order G a) o} {inp : Inputs Space (order G a)}
    {Q V : Finset Space}

def ExactTotal (a : B → Space) (p : I → G) (x : I → Space)
    (S : Scheme Space Space W) (w : Coeff) (Q : Finset Space) :=
  (Fintype.card B : ℝ) + ∑ i : I,
    price S w 1 (C 0) (mask Q (listView a p x (.inl i)))

def Order105 (s : Scheme Space Space W) (w : Coeff) : Prop :=
  ∀ (P F : Type) (frames : Finset F) (data : F → Evaluation.Frame P Space)
    (roots : Finset P) (neighbours : P → Finset P) (θ : P → P → ℝ) (pressure : ℝ),
    ∃ c : Finset P → ℝ, ∀ S, (∑ j ∈ frames, (data j).value s w S) +
      pressure * (∑ i ∈ roots, Degree.crowd i (neighbours i) (θ i) S) =
      ∑ T ∈ S.powerset with 2 ≤ T.card ∧ T.card ≤ 105, c T

def LocalSelection (s : Scheme Space Space W) (w : Coeff) : Prop :=
  ∀ (F U Y : Type) [Fintype F] [Fintype U] [DecidableEq U] [Nonempty U]
    (O : Observations s F U), capacity s O →
    ∀ (C : Ledger.Pattern Y) (T : Set (Ledger.Pattern Y)),
    let L := localCell s O w
    (∀ f, L.Accurate f → ∃ t : Ledger.Atlas F Y,
      t.LocalGeometry L C ∧ t.placed 0 f ∧ t.view 0 f ∈ T) →
    0 ≤ L.energy ∧ (C ∉ T → 0 < L.energy)

theorem certificate (pos : 0 < order G a) (even : Even (order G a)) (idx : n ≤ 48)
    (st : SelectedTable a p x V n o r inp) (count : inp.g = retainedCount a p) :
    ∃ Q : Finset Space, V ⊆ Q ∧ inp.table = table Q ∧ inp.compactSet = cube Q ∧
    ∃ w : Coeff, Calibrated (plan r inp) w ∧
      ExactTotal a p x (plan r inp) w Q = 0 ∧ Order105 (plan r inp) w ∧
      LocalSelection (plan r inp) w := by
  obtain ⟨Q,hQ,hc,ht,hk⟩ := inspection st
  obtain ⟨w,hw,degree,sel⟩ := Result.conditional105 r inp pos even idx
  exact ⟨Q,hQ,ht,hk,w,hw,target_sum st count hc w,degree,sel⟩

variable {R E : Type} [CommRing R] [IsDomain R] [CharZero R]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact upper-bound interface. No supplied selector, root enumeration,
order bound, interpolation, seed, or set of calibrated penalties is required.
A division-ring embedding is still an input for the subgroup constructed here.
This statement alone is not the unconditional continuum theorem. -/
theorem finite_reduction (sys : System G E R) (a : B → Space) (i : B)
    (sep : ∀ i j r, a i - a j = embed r → i = j)
    (full : ∀ v : Space, (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
      ∃ r : Lattice, embed r = v)
    (p : I → G) (x : I → Space) (hp : ∃ j, p j = 1)
    (roots : ∀ j, x j ∈ CommonRead.points a) :
    let h := order G a
    0 < h ∧ Even h ∧ h ≤ 48 ∧
    ∃ (H : Subgroup G) (n : ℕ) (tag : G → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      (∀ g ∈ H, (sys.residue.mapMatrix (sys.A g))^25 = 1) ∧ Upper.Free H ∧
      ∀ (L : Type) [DivisionRing L] (e : MonoidAlgebra ℚ H →+* L), Function.Injective e →
      ∃ (W : Type) (o : Degree.Orientation Space Space W) (r : Prepared a p x n h o),
      ∀ V : Finset Space, ∃ Q : Finset Space, V ∪ anchors a ⊆ Q ∧
      ∃ P : Degree.Poly Space, P.totalDegree ≤ min (8*h) 48 ∧
      ∀ ε : ℝ, 0 < ε → ∃ inp : Inputs Space h,
        inp.ε = ε ∧ inp.P = P ∧ inp.g = retainedCount a p ∧
        inp.table = table Q ∧ inp.compactSet = cube Q ∧
        SelectedTable a p x (V ∪ anchors a) n o r inp ∧
        ∃ w : Coeff, Calibrated (plan r inp) w ∧
          ExactTotal a p x (plan r inp) w Q = 0 ∧ Order105 (plan r inp) w ∧
          LocalSelection (plan r inp) w := by
  obtain ⟨pos,even,sz,H,N,t,hn,sur,labels,red,free,make⟩ :=
    reduction105 sys a i sep full p x hp roots
  refine ⟨pos,even,sz,H,N,t,hn,sur,labels,red,free,?_⟩
  intro L inst e he
  obtain ⟨W,o,r,assemble⟩ := make L e he
  refine ⟨W,o,r,?_⟩
  intro V
  obtain ⟨orig,hg,st,tune⟩ := assemble (V ∪ anchors a)
  obtain ⟨Q,hQ,hc,ht,hk⟩ := inspection st
  refine ⟨Q,hQ,orig.P,orig.small,?_⟩
  intro ε hε
  obtain ⟨inp,ep,same,tab,box,g,sel,_⟩ := tune ε hε
  obtain ⟨w,hw,deg,test⟩ := Result.conditional105 r inp pos even hn
  have hc' : queries ∅ o (order G a) inp.P ⊆ Q := same.symm ▸ hc
  exact ⟨inp,ep,same,g.trans hg,tab.trans ht,box.trans hk,sel,
    w,hw,target_sum sel (g.trans hg) hc' w,deg,test⟩

end
end PairLab.Verified
