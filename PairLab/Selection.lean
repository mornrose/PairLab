module
public import PairLab.System
public import PairLab.WindowInputs
@[expose] public section

/-! Construct the selector and the table used for calibration after the
orientation filter is fixed. Its successful tests already imply A = 1.
The inspection list can be enlarged arbitrarily prior to this step. -/
namespace PairLab.Periodic
open Geometry RealData LocalModel PairStabilizer Orientation Assembled
open MvPolynomial WindowInputs
open scoped Classical
noncomputable section

variable {B I G E W : Type} [Fintype B] [Group G] [DistribMulAction G Space]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : B → Space} {p : I → G} {x : I → Space} {n : ℕ}
    {o : Degree.Orientation Space Space W}

structure SelectedTable (a : B → Space) (p : I → G) (x : I → Space)
    (V : Finset Space) (n : ℕ) (o : Degree.Orientation Space Space W)
    (r : Prepared a p x n (order G a) o) (b' : Inputs Space (order G a)) : Prop where
  size : b'.m = Fintype.card B
  patch : ∃ F : Finset Space, V ⊆ F ∧
    (∀ v, Rooted.Boolean v → 0 ≤ eval v b'.P ∧ (eval v b'.P = 0 ↔ View G q (b a) a F v)) ∧
    (∀ v, Rooted.Boolean v → eval v b'.P = 0 → eval v (o.poly o.pair) = 1) ∧
    ∃ Q : Finset Space, queries F o (order G a) b'.P ⊆ Q ∧
      b'.table = table Q ∧ b'.compactSet = cube Q
  passed : ∀ v ∈ b'.table, Certificate.accepts (plan r b') v → Certificate.A (plan r b') v = 1
  reference : ∀ j, Agree (D a) (directions a p j) 1 →
    eval (listView a p x j) b'.P = 0

theorem realize_selector (sp : Spatial G q E) (full : Full (b a))
    (roots : ∀ i, x i ∈ CommonRead.points a)
    (r : Prepared a p x n (order G a) o) (i : B) (V : Finset Space)
    (g : ℕ) (hg : 0 < g) (ε : ℝ) (he : 0 < ε) :
    ∃ b' : Inputs Space (order G a), b'.g = g ∧ b'.ε = ε ∧ SelectedTable a p x V n o r b' := by
  obtain ⟨F,P,cover,degree,ok⟩ := local_selector sp full a (fun _ => rfl) i
    (V ∪ used (o.poly o.pair))
  let Q := queries F o (order G a) P
  let inp := inputs (h := order G a) Q P degree (fun v hv => (ok v hv).1)
    (Fintype.card B) g (Fintype.card_pos_iff.mpr ⟨i⟩) hg ε he
  have active (v : Space → ℝ) (hv : Rooted.Boolean v) (hz : eval v P = 0) :
      eval v (o.poly o.pair) = 1 :=
    retained a full r F (fun _ _ h => eval_agree _ (fun j hj =>
      h j (cover (Finset.mem_union_right _ hj)))) v hv ((ok v hv).2.mp hz)
  refine ⟨inp,rfl,rfl,rfl,⟨F,Finset.subset_union_left.trans cover,ok,active,Q,
    Finset.Subset.refl _,rfl,rfl⟩,?_,?_⟩
  · exact fun v hv h => active v (table_bits (Q:=Q) hv).1 h.2.2
  · intro j hj
    exact (ok _ (boolean a p x j)).2.mpr (on_target a full p x roots j hj F)

variable [Fintype I]

def retainedCount (a : B → Space) (p : I → G) :=
  (Finset.univ.filter fun i => Agree (D a) (p i) 1).card

theorem retained_pos (a : B → Space) (hp : ∃ i, p i = 1) :
    0 < retainedCount a p := by
  obtain ⟨i,hi⟩ := hp
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [hi]; exact fun _ => rfl⟩⟩

open Certificate

/-- Once the roots and gates of the real reference list are supplied,
the occupancy, alignment and norm equations follow from construction.
Only the original rows appear in the energy, never the supplemental rows. -/
theorem reference_zero {U : Type} [Fintype U] [DecidableEq U] {V : Finset Space}
    {r : Prepared a p x n (order G a) o} {inp : Inputs Space (order G a)}
    (st : SelectedTable a p x V n o r inp) (count : inp.g = retainedCount a p)
    (O : Observations (plan r inp) I U) {w : Coeff} (hw : Calibrated (plan r inp) w)
    (cap : capacity (plan r inp) O) (size : Fintype.card U = Fintype.card B)
    {Q : Finset Space} (cover : queries ∅ o (order G a) inp.P ⊆ Q)
    (views : ∀ i, O.v i = mask Q (listView a p x (.inl i)))
    (exactG : ∀ i, eval (O.v i) (O.G i) = 0)
    (gate : ∀ i, Agree (D a) (p i) 1 → O.gate i = 1) :
    (localCell (plan r inp) O w).energy = 0 := by
  have retained (i : I) : A (plan r inp) (O.v i) ≠ 0 ↔ Agree (D a) (p i) 1 := by
    rw [views]
    change eval (mask Q (listView a p x (.inl i))) (o.poly o.pair) ≠ 0 ↔ _
    rw [(masked_values cover _).2.1,r.correct]
    change (selected (D a) (p i) : ℝ) ≠ 0 ↔ _
    by_cases hi : Agree (D a) (p i) 1 <;> simp [selected,hi]
  apply target_zero (plan r inp) O hw cap (size.trans st.size.symm) _ exactG
  · intro i
    rw [views]
    exact (masked_values cover _).2.2.2.1.trans (r.common _)
  · intro i hi
    have hag := (retained i).mp hi
    rw [views] at hi ⊢
    have hact : eval (listView a p x (.inl i)) (o.poly o.pair) ≠ 0 :=
      fun he => hi ((masked_values cover _).2.1.trans he)
    exact ⟨(accepts_mask cover _).mpr
      (r.test inp (.inl i) hact (st.reference (.inl i) hag)),gate i hag⟩
  · change _ = inp.g
    rw [count, retainedCount]
    apply congrArg Finset.card
    ext i
    rw [Finset.mem_filter,Finset.mem_filter,retained]

theorem tune (sp : Spatial G q E) (full : Full (b a))
    (roots : ∀ i, x i ∈ CommonRead.points a) (hp : ∃ i, p i = 1)
    (i : B) (V : Finset Space) (pos : 0 < order G a) (even : Even (order G a))
    (idx : n ≤ 48) (r : Prepared a p x n (order G a) o) :
    ∃ inp : Inputs Space (order G a),
    inp.g = retainedCount a p ∧ SelectedTable a p x V n o r inp ∧
    ∀ ε : ℝ, 0 < ε → ∃ inp' : Inputs Space (order G a),
      inp'.ε = ε ∧ inp'.P = inp.P ∧ inp'.table = inp.table ∧
      inp'.compactSet = inp.compactSet ∧ inp'.g = inp.g ∧
      SelectedTable a p x V n o r inp' ∧ Upper.Calibrates (plan r inp') o := by
  obtain ⟨inp,hg,_,st⟩ := realize_selector sp full roots r i V _ (retained_pos a hp) 1 one_pos
  refine ⟨inp,hg,st,?_⟩
  intro ε he
  let inp' := {inp with ε := ε, εpos := he}
  exact ⟨inp',rfl,rfl,rfl,rfl,rfl,⟨st.size, st.patch,st.passed,st.reference⟩,
    calibrated105 r inp' pos even idx⟩

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

/-- The only subgroup-dependent input used after constructing H is a
division-ring embedding for its rational group algebra. The original
orientations, their centers, and all inspection sets are quantified
before any competitor is examined. -/
theorem reduction105 (sys : System G E R) (a : B → Space) (i : B)
    (sep : ∀ i j r, a i - a j = embed r → i = j)
    (complete : ∀ v : Space, (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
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
      ∀ V : Finset Space, ∃ inp : Inputs Space h,
      inp.g = retainedCount a p ∧ SelectedTable a p x V n o r inp ∧
      ∀ ε : ℝ, 0 < ε → ∃ inp' : Inputs Space h,
        inp'.ε = ε ∧ inp'.P = inp.P ∧ inp'.table = inp.table ∧
        inp'.compactSet = inp.compactSet ∧ inp'.g = inp.g ∧
        SelectedTable a p x V n o r inp' ∧ Upper.Calibrates (plan r inp') o := by
  let _ : Nonempty B := ⟨i⟩
  have full := (full_iff a).mpr complete
  obtain ⟨pos,even,small,H,N,t,hn,sur,lab,red,free,build⟩ := arithmetic sys a p x sep full
  refine ⟨pos,even,small,H,N,t,hn,sur,lab,red,free,?_⟩
  intro L inst e he
  obtain ⟨W,o,r⟩ := build L e he
  exact ⟨W,o,r,fun V => tune sys.s full roots hp i V pos even hn r⟩

end
end PairLab.Periodic
