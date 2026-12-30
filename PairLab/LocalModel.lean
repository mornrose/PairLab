module
public import PairLab.PairStabilizer
public import PairLab.Rooted
public import PairLab.Result
@[expose] public section

/-! The point group in the local selector is the pair stabilizer itself.
There is no finite orbit, index, point count or degree assumption on it. -/
namespace PairLab.LocalModel
open Rooted PairStabilizer Compression Degree Orientation MvPolynomial
open scoped Classical
noncomputable section
local instance (priority := high) : DecidableEq Torus := fun a b => Classical.propDecidable (a=b)

variable {X E B G : Type} [AddCommGroup X] [Group G] [DistribMulAction G X]
  [Fintype B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : X →+ Torus} {b : B → Torus}

/-- Physical space and the additive coordinates used by the group ring
may differ by a change of basis. -/
structure Spatial (G : Type) [Group G] [DistribMulAction G X] (q : X →+ Torus)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ρ : G →* (E ≃ₗᵢ[ℝ] E)
  faithful : Function.Injective ρ
  e : X ≃+ E
  equivariant : ∀ (g : G) x, e (g • x) = ρ g (e x)
  L : Module.Basis (Fin 3) ℝ E
  lattice : ∀ x, x ∈ q.ker ↔ e x ∈ AxisOrders.lattice L

theorem keep_lattice (s : Spatial G q E) (full : Full b)
    (j : J G q b) (x : E) (hx : x ∈ AxisOrders.lattice s.L) :
    (s.ρ.comp (J G q b).subtype j) x ∈ AxisOrders.lattice s.L := by
  obtain ⟨y,rfl⟩ := s.e.surjective x
  change s.ρ j.val (s.e y) ∈ _
  rw [← s.equivariant, ← s.lattice]
  exact (ker_iff full j y).mpr ((s.lattice y).mpr hx)

theorem select (s : Spatial G q E) (full : Full b)
    (r : B → X) (hr : ∀ i, q (r i) = b i)
    (i : B) (A : Layout (differences b) X) :
    ∃ P : Poly X, P.totalDegree ≤ selectorCost (Nat.card (Sym G (displacements q b))) ∧
      ∀ v, Boolean v → 0 ≤ eval v P ∧
        (eval v P = 0 ↔ Selected G q b r (A.occupied v) ∧ A.consistent v) := by
  have hl : Liftable q b := fun j => ⟨r j,hr j⟩
  let _ := action G full hl
  obtain ⟨P,hP,hv⟩ := patch_selector (s.ρ.comp (J G q b).subtype)
    (s.faithful.comp Subtype.val_injective) s.L (keep_lattice s full) _
      (preserves G full hl) (target b i) A
  refine ⟨P,hP,fun v he => ⟨(hv v he).1,?_⟩⟩
  rw [(hv v he).2, correct_iff G full hl r hr i]

def matchesAt (r : B → X) (q : X →+ Torus) (g : G) (i : B) (x : X) :=
  ∃ j, q x = q (g • (r j - r i))

def View (G : Type) [Group G] [DistribMulAction G X]
    (q : X →+ Torus) (b : B → Torus) (r : B → X) (F : Finset X) (v : X → ℝ) : Prop :=
  ∃ g : J G q b, ∃ i : B, ∀ x ∈ F, v x = 1 ↔ matchesAt r q g.val i x

def layout (hl : Liftable q b) (i : B) (V : Finset X) : Layout (differences b) X where
  root := delta b i i
  site := lift hl
  repeated := V.filter fun x => q x ∈ differences b
  label := fun x => if h : q x ∈ differences b then ⟨q x,h⟩ else delta b i i
  extra := V.filter fun x => q x ∉ differences b

def extend (hl : Liftable q b) (V : Finset X) := V ∪ Finset.univ.image (lift hl)

theorem covers (hl : Liftable q b) (V : Finset X) (w : differences b) :
    lift hl w ∈ extend hl V :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem mem_image (T : Finset (differences b)) (w : differences b) :
    w.val ∈ T.image Subtype.val ↔ w ∈ T := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨z,h,e⟩ => Subtype.ext e ▸ h,fun h => ⟨w,h,rfl⟩⟩

theorem readback {hl : Liftable q b} {V : Finset X} {v : X → ℝ} {i : B}
    (h : (layout hl i V).consistent v) (x : X) (hx : x ∈ extend hl V) :
    v x = 1 ↔ q x ∈ ((layout hl i V).occupied v).image Subtype.val := by
  have hit (w : differences b) :
      w.val ∈ ((layout hl i V).occupied v).image Subtype.val ↔ v (lift hl w) = 1 := by
    rw [mem_image,Layout.mem]
    rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · by_cases hd : q x ∈ differences b
    · let w : differences b := ⟨q x,hd⟩
      have ho : v x = v (lift hl w) := by
        have hf := h.2.1 x (Finset.mem_filter.mpr ⟨hx,hd⟩)
        simpa only [layout,dite_eq_left hd,w] using hf
      exact (congrArg (· = (1:ℝ)) ho).to_iff.trans (hit w).symm
    · have h0 := h.2.2 x (Finset.mem_filter.mpr ⟨hx,hd⟩)
      exact iff_of_false (by rw [h0];exact zero_ne_one) (fun h => by
        obtain ⟨w,_,he⟩ := Finset.mem_image.mp h
        exact hd (he ▸ w.property))
  · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    rw [lift_eq]
    exact (hit w).symm

theorem from_view (hl : Liftable q b) (i : B) (V : Finset X) (r : B → X)
    (hr : ∀ j, q (r j) = b j) {v : X → ℝ} (hv : Boolean v)
    (h : View G q b r (extend hl V) v) :
    Selected G q b r ((layout hl i V).occupied v) ∧ (layout hl i V).consistent v := by
  obtain ⟨g,o,h⟩ := h
  have inD (j : B) : q (g.val • (r j - r o)) ∈ differences b := by
    rw [moves_difference g, map_sub,hr,hr]
    exact (delta b o j).property
  have hvw (w : differences b) :
      w ∈ (layout hl i V).occupied v ↔ ∃ j, w.val = q (g.val • (r j-r o)) := by
    rw [Layout.mem]
    change v (lift hl w) = 1 ↔ _
    rw [h _ (covers hl V w)]
    simp only [matchesAt,lift_eq]
  constructor
  · refine ⟨g.val,g.property,q (g.val • r o),fun z => ⟨?_,?_⟩⟩
    · rintro hmem
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨j,hj⟩ := (hvw w).mp hw
      exact ⟨j,by rw [hj,smul_sub,map_sub,sub_add_cancel]⟩
    · rintro ⟨j,hj⟩
      have he : q (g.val • (r j-r o)) = z := by rw [smul_sub,map_sub,hj,add_sub_cancel_right]
      let w : differences b := ⟨z,he ▸ inD j⟩
      exact Finset.mem_image.mpr ⟨w,(hvw w).mpr ⟨j,he.symm⟩,rfl⟩

  · refine ⟨?_,?_,?_⟩
    · apply (Layout.mem _ v _).mp
      apply (hvw _).mpr
      exact ⟨o,by change b i - b i = _; simp⟩
    · intro y hy
      obtain ⟨h1,hd⟩ := Finset.mem_filter.mp hy
      have hw : v y = 1 ↔ v ((layout hl i V).site ((layout hl i V).label y)) = 1 := by
        rw [h y (Finset.mem_union_left _ h1),← Layout.mem,hvw]
        simp only [matchesAt,layout,dite_eq_left hd]
      rcases hv y with e|e <;> rcases hv ((layout hl i V).site ((layout hl i V).label y))
        with d|d <;> simp_all only [zero_ne_one,iff_false,iff_true,not_true_eq_false]
    · intro y hy
      obtain ⟨h1,hd⟩ := Finset.mem_filter.mp hy
      refine (hv y).resolve_right fun he => ?_
      obtain ⟨j,hj⟩ := (h y (Finset.mem_union_left _ h1)).mp he
      exact hd (hj.symm ▸ inD j)

theorem to_view (hl : Liftable q b) (i : B) (V : Finset X) (r : B → X)
    {v : X → ℝ} (hs : Selected G q b r ((layout hl i V).occupied v))
    (hc : (layout hl i V).consistent v) :
    View G q b r (extend hl V) v := by
  obtain ⟨g,hg,t,ht⟩ := hs
  have root : (0 : Torus) ∈ ((layout hl i V).occupied v).image Subtype.val :=
    Finset.mem_image.mpr ⟨_,(Layout.mem _ _ _).mpr hc.1,sub_self (b i)⟩
  obtain ⟨o,ho⟩ := (ht 0).mp root
  rw [zero_add] at ho
  refine ⟨⟨g,hg⟩,o,?_⟩
  intro y hy
  change v y = 1 ↔ matchesAt r q g o y
  rw [readback hc y hy, ht, ← ho]
  unfold matchesAt
  exact exists_congr fun j => by rw [smul_sub,map_sub,eq_sub_iff_add_eq,eq_comm]

/-- Full lifting of the local selector. The frame's query set may contain
extra sites not in the difference set, and repeated representatives of a class.
The bound does not depend on the number of roots or of observed sites. -/
theorem local_selector (s : Spatial G q E) (full : Full b)
    (r : B → X) (hr : ∀ i, q (r i) = b i) (i : B) (V : Finset X) :
    ∃ (F : Finset X) (P : Poly X), V ⊆ F ∧
      P.totalDegree ≤ selectorCost (Nat.card (Sym G (displacements q b))) ∧
      ∀ v, Boolean v → 0 ≤ eval v P ∧ (eval v P = 0 ↔ View G q b r F v) := by
  have hl : Liftable q b := fun j => ⟨r j,hr j⟩
  obtain ⟨P,hp,hv⟩ := select s full r hr i (layout hl i V)
  refine ⟨extend hl V,P,Finset.subset_union_left,hp,fun v h => ⟨(hv v h).1,?_⟩⟩
  rw [(hv v h).2]
  exact ⟨fun he => to_view hl i V r he.1 he.2, from_view hl i V r hr h⟩

end
end PairLab.LocalModel
