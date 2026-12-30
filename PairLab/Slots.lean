module
public import PairLab.Selection
public import PairLab.FlatWindows

@[expose] public section
namespace PairLab.Periodic
open Geometry LocalModel RealData PairStabilizer MvPolynomial WindowInputs
open Certificate Assembled FlatWindows
open scoped Classical
noncomputable section

variable {B I G E W : Type} [Fintype B] [Group G] [DistribMulAction G Space]
    {a : B → Space} {p : I → G} {x : I → Space} {n : ℕ}
    {o : Degree.Orientation Space Space W}

def anchors (a : B → Space) := Finset.univ.image (lift (liftable a))

def filled (a : B → Space) (v : Space → ℝ) := (anchors a).filter fun y => v y = 1

theorem slots_exact {F : Finset Space} {v : Space → ℝ}
    (sep : ∀ i j r, a i - a j = embed r → i = j) (full : Full (b a))
    (inc : anchors a ⊆ F) (view : View G q (b a) a F v) :
    (filled a v).card = Fintype.card B := by
  obtain ⟨g,i,h⟩ := view
  let _ := action G full (liftable a)
  let label (j : B) := g • delta (b a) i j
  let site (j : B) := lift (liftable a) (label j)
  have eq (j : B) : q (site j) = q (g.val • (a j - a i)) := by
    rw [show site j = lift (liftable a) (label j) by rfl,lift_eq]
    exact move_of_lift full (liftable a) g (x := delta (b a) i j)
      (v := a j - a i) (by rw [map_sub];rfl)
  have inj : Function.Injective site := by
    intro j k hj
    have hk := (eq j).symm.trans ((congrArg q hj).trans (eq k))
    have he := (quotient_eq full g _ _).mp hk
    rw [map_sub,map_sub] at he
    exact RealData.injective a sep (sub_left_inj.mp he)

  have he : filled a v = Finset.univ.image site := by
    ext z
    constructor
    · intro hz
      obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hz
      obtain ⟨j,hj⟩ := (h _ (inc hm)).mp ho
      refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
      have same := (eq j).trans hj.symm
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hm
      exact congrArg (lift (liftable a)) (show label j = k from Subtype.ext
        ((lift_eq (liftable a) (label j)).symm.trans (same.trans (lift_eq _ k))))
    · intro hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      have hm : site j ∈ anchors a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.mem_filter.mpr ⟨hm,(h _ (inc hm)).mpr ⟨j,eq j⟩⟩
  rw [he,Finset.card_image_of_injective _ inj,Finset.card_univ]

variable {Z P K : Type} [Fintype P] [Fintype K] [MetricSpace E]

omit [Fintype K] in
theorem reading_bounds {S : Scene E P Z K} (ok : S.Spaced) (z : Z) :
    S.occupancy z ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hit : ∃ p, S.weight p z ≠ 0
  · obtain ⟨p,hp⟩ := hit
    rw [Scene.occupancy_eq ok hp]
    exact S.bounds p z
  · push Not at hit
    simp [Scene.occupancy,hit]

variable {Q : Finset Space}

def raw (S : Scene E P Q K) (y : Space) : ℝ :=
  if h : y ∈ Q then S.occupancy ⟨y,h⟩ else 0

omit [Fintype K] in
theorem on_query (S : Scene E P Q K) (y : Q) :
    raw S y.val = S.occupancy y := by simp [raw]

omit [Fintype K] in
theorem in_cube {S : Scene E P Q K} (ok : S.Spaced) : raw S ∈ cube Q := by
  have mask_eq : mask Q (raw S) = raw S := by
    funext i; by_cases h : i ∈ Q <;> simp [mask,raw,h]
  rw [← mask_eq]
  exact mask_mem_cube (fun j hj => by rw [raw, dite_eq_left hj]; exact reading_bounds ok _)

theorem in_table {S : Scene E P Q K} (ok : S.Spaced) (sm : S.penalty < threshold S.ε) :
    raw S ∈ table Q := by
  have mask_eq : mask Q (raw S) = raw S := by
    funext i; by_cases h : i ∈ Q <;> simp [mask,raw,h]
  rw [← mask_eq]
  exact mask_mem_table (fun j hj => by rw [raw,dite_eq_left hj]; exact Scene.boolean ok sm _)

variable {V : Finset Space} {r : Prepared a p x n (order G a) o}
    {inp : Inputs Space (order G a)}

theorem filled_length (st : SelectedTable a p x V n o r inp)
    (sep : ∀ i j r, a i - a j = embed r → i = j) (full : Full (b a))
    (inc : anchors a ⊆ V) {v : Space → ℝ}
    (bits : Rooted.Boolean v) (pass : accepts (plan r inp) v) :
    (filled a v).card = (plan r inp).m := by
  obtain ⟨F,hF,fits,_⟩ := st.patch
  have view := (fits v bits).2.mp pass.2.2
  exact (slots_exact sep full (inc.trans hF) view).trans st.size.symm

theorem one_at_slot {S : Scene E P Q K} (ok : S.Spaced) (sm : S.penalty < threshold S.ε)
    (a : B → Space) (y : Space) (hy : y ∈ filled a (raw S)) :
    ∃ z : Q, z.val = y ∧ ∃! p : P, dist (S.point p) (S.prediction z) < S.ε := by
  have eq := (Finset.mem_filter.mp hy).2
  unfold raw at eq
  split at eq
  · next h => exact ⟨⟨y,h⟩,rfl,(Scene.occupied_iff ok sm _).mp eq⟩
  · exact absurd eq zero_ne_one

variable {F U : Type}

def observe (st : SelectedTable a p x V n o r inp)
    (sep : ∀ i j r, a i - a j = embed r → i = j) (full : Full (b a))
    (inc : anchors a ⊆ V) (ht : inp.table = table Q) (hk : inp.compactSet = cube Q)
    (S : F → Scene E P Q K) (ok : ∀ f, (S f).Spaced)
    (margin : ∀ f, inp.ε ≤ threshold (S f).ε)
    (gate : F → ℝ) (limits : ∀ f, 0 < gate f ∧ gate f ≤ 1)
    (charge : F → Space → U) : Observations (plan r inp) F U where
  gate := gate
  G f := C (S f).penalty
  v f := raw (S f)
  slots f := (filled a (raw (S f))).toList.map (charge f)
  bounded f := by change _ ∈ inp.compactSet; rw [hk]; exact in_cube (ok f)
  range := limits
  geo f := by rw [eval_C]; exact Scene.nonneg (ok f)
  discrete f small := by
    rw [eval_C] at small
    change _ ∈ inp.table
    rw [ht]
    exact in_table (ok f) (small.trans_le (margin f))
  retained f small pass := by
    rw [eval_C] at small
    exact st.passed _ (ht.symm ▸ in_table (ok f) (small.trans_le (margin f))) pass
  enough f small pass := by
    rw [eval_C] at small
    have bits := (table_bits (in_table (ok f) (small.trans_le (margin f)))).1
    rw [List.length_map,Finset.length_toList,filled_length st sep full inc bits pass]

/-- Actual window sums, with independent geometric error. Once a reference
origin and an inspection region have been fixed, only the capacity argument
and its geometric realization are needed for the lower inequality. -/
theorem scene_bound [Fintype F] [Fintype U] [DecidableEq U]
    (st : SelectedTable a p x V n o r inp)
    (sep : ∀ i j r, a i - a j = embed r → i = j) (full : Full (b a))
    (inc : anchors a ⊆ V) (ht : inp.table = table Q) (hk : inp.compactSet = cube Q)
    (S : F → Scene E P Q K) (ok : ∀ f, (S f).Spaced)
    (margin : ∀ f, inp.ε ≤ threshold (S f).ε)
    (gate : F → ℝ) (limits : ∀ f, 0 < gate f ∧ gate f ≤ 1)
    (charge : F → Space → U) {w : Coeff} (hw : Calibrated (plan r inp) w)
    (cap : capacity _ (observe st sep full inc ht hk S ok margin gate limits charge)) :
    0 ≤ (Fintype.card U : ℝ) + ∑ f, price (plan r inp) w (gate f) (C (S f).penalty) (raw (S f)) :=
  Ledger.Cell.energy_nonneg (local_tests _ _ hw cap)

end
end PairLab.Periodic
