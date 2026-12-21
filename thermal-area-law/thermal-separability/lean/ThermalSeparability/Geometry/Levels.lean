import ThermalSeparability.Statements
import JointAreaLaws.Paths

/-! Shortest paths, inner boundary sites and the true distance levels. -/
namespace ThermalSeparability
open JointAreaLaws Finset

variable {D d r : ℕ} {Λ : Box D d} {A C : Λ.Region}

theorem closest_boundary {x y : Λ.Point} (hx : x ∈ A) (hy : y ∉ A) :
    ∃ z ∈ inner Λ A, Λ.distance x z + Λ.distance z y = Λ.distance x y := by
  induction h : Λ.distance x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    obtain ⟨u,hu,huy⟩ := Λ.step_towards (show x ≠ y from fun e => hy (e ▸ hx))
    by_cases ha : u ∈ A
    · obtain ⟨z,hz,he⟩ := ih (Λ.distance u y) (by omega) ha rfl
      exact ⟨z,hz,by
        have := Λ.distance_triangle x u z
        have := Λ.distance_triangle x z y
        omega⟩
    · exact ⟨x,mem_filter.mpr ⟨hx,u,ha,hu⟩,by rw [Λ.distance_self, zero_add,h]⟩

theorem constant_coord {x y z : Λ.Point}
    (h : Λ.distance x z + Λ.distance z y = Λ.distance x y)
    (i : Fin D) (he : x i = y i) : x i = z i := by
  let f (j : Fin D) := Nat.dist (x j).val (y j).val
  let g (j : Fin D) := Nat.dist (x j).val (z j).val + Nat.dist (z j).val (y j).val
  have hc : ∀ j ∈ univ, f j ≤ g j := fun j _ => by unfold f g Nat.dist; omega
  have hh : ∑ j, f j = ∑ j, g j := by
    unfold g
    rw [sum_add_distrib]
    exact h.symm
  have h0 := (sum_eq_sum_iff_of_le hc).mp hh i (mem_univ i)
  have h1 : f i = 0 := Nat.dist_eq_zero (congrArg Fin.val he)
  exact Fin.ext (Nat.eq_of_dist_eq_zero (by unfold g at h0; omega))

theorem gap_flip (gap : Λ.Gap A C r) : Λ.Gap C A r := by
  obtain ⟨x,hx,y,hy,he⟩ := gap.1
  exact ⟨⟨y,hy,x,hx,(Λ.distance_symm _ _).trans he⟩,
    fun u hu v hv => (gap.2 v hv u hu).trans_eq (Λ.distance_symm _ _)⟩

theorem gap_pos (dis : Disjoint A C) (gap : Λ.Gap A C r) : 0 < r := by
  obtain ⟨x,hx,y,hy,he⟩ := gap.1
  apply Nat.pos_of_ne_zero
  intro hr
  exact disjoint_left.mp dis ((Λ.distance_zero (he.trans hr)) ▸ hx) hy

theorem inner_pos (dis : Disjoint A C) (gap : Λ.Gap A C r) : 0 < (inner Λ A).card := by
  obtain ⟨x,hx,y,hy,_⟩ := gap.1
  obtain ⟨z,hz,_⟩ := closest_boundary hx (disjoint_right.mp dis hy)
  exact card_pos.mpr ⟨z,hz⟩

theorem area_pos (dis : Disjoint A C) (gap : Λ.Gap A C r) : 0 < area Λ A C :=
  lt_min (inner_pos dis gap) (inner_pos dis.symm (gap_flip gap))

theorem inner_le_edges (Λ : Box D d) (A : Λ.Region) : (inner Λ A).card ≤ Λ.boundary A := by
  have ha : inner Λ A ⊆ (Λ.edges A).image Prod.fst := by
    intro x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hx,hy,he⟩,rfl⟩
  exact (card_le_card ha).trans card_image_le

theorem edges_le_inner (Λ : Box D d) (A : Λ.Region) :
    Λ.boundary A ≤ (inner Λ A).card * 3^D := by
  let f (x : Λ.Point) := (Λ.ball x 1).image fun y => (x,y)
  have ha : Λ.edges A ⊆ (inner Λ A).biUnion f := by
    rintro ⟨x,y⟩ he
    obtain ⟨_,hx,hy,h⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,y,hy,h⟩,
      mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h.le⟩,rfl⟩⟩
  apply ((card_le_card ha).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _x ∈ inner Λ A, 3^D :=
      sum_le_sum fun x _ => card_image_le.trans (Λ.ball_card x 1)
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

def level (h : A.Nonempty) (x : Λ.Point) := A.inf' h (fun a => Λ.distance a x)

theorem level_eq (h : A.Nonempty) (x : Λ.Point) :
    ∃ a ∈ A, level h x = Λ.distance a x :=
  exists_mem_eq_inf' h _

theorem level_lip (h : A.Nonempty) (x y : Λ.Point) :
    level h x ≤ level h y + Λ.distance x y := by
  obtain ⟨a,ha,e⟩ := level_eq h y
  rw [e, Λ.distance_symm x y]
  exact (inf'_le (fun a => Λ.distance a x) ha).trans (Λ.distance_triangle a y x)

theorem level_zero (h : A.Nonempty) (x : Λ.Point) : level h x = 0 ↔ x ∈ A := by
  constructor
  · intro hx
    obtain ⟨a,ha,he⟩ := level_eq h x
    exact Λ.distance_zero (he.symm.trans hx) ▸ ha
  · intro hx
    exact Nat.eq_zero_of_le_zero ((inf'_le (fun a => Λ.distance a x) hx).trans_eq
      (Λ.distance_self x))

theorem level_sphere (h : A.Nonempty) {x : Λ.Point} (hx : 0 < level h x) :
    ∃ a ∈ inner Λ A, Λ.distance a x = level h x := by
  obtain ⟨u,hu,he⟩ := level_eq h x
  obtain ⟨z,hz,hd⟩ := closest_boundary hu (mt (level_zero h x).mpr hx.ne')
  have hm : level h x ≤ Λ.distance z x :=
    inf'_le (fun a => Λ.distance a x) (mem_filter.mp hz).1
  exact ⟨z,hz,by omega⟩

def sphere (Λ : Box D d) (x : Λ.Point) (m : ℕ) :=
  univ.filter fun y => Λ.distance x y = m

theorem sphere_ball (Λ : Box D d) (x : Λ.Point) (m : ℕ) :
    sphere Λ x m ⊆ Λ.ball x m :=
  fun _ hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.le⟩

theorem level_count (h : A.Nonempty) (i : ℕ) (hi : 1 ≤ i) (w : ℕ)
    (hc : ∀ z ∈ inner Λ A, (sphere Λ z i).card ≤ w) :
    (univ.filter (fun x => level h x = i)).card ≤ (inner Λ A).card*w := by
  have he : univ.filter (fun x => level h x = i) ⊆
      (inner Λ A).biUnion (fun z => sphere Λ z i) := by
    intro x hx
    have hxi := (mem_filter.mp hx).2
    obtain ⟨z,hz,he⟩ := level_sphere h (show 0 < level h x by omega)
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,he.trans hxi⟩⟩
  apply ((card_le_card he).trans card_biUnion_le).trans
  exact (sum_le_sum (s := inner Λ A) (g := fun _ => w) hc).trans_eq
    (by rw [sum_const,Nat.nsmul_eq_mul])

theorem distance_strip (gap : Λ.Gap A C r) (hr : 0 < r) (w : ℕ)
    (hc : ∀ i, 1 ≤ i → i < r → ∀ z ∈ inner Λ A, (sphere Λ z i).card ≤ w) :
    Nonempty (Strip Λ A C (r-1) ((inner Λ A).card*w)) := by
  obtain ⟨a,ha,_,_,_⟩ := gap.1
  let h : A.Nonempty := ⟨a,ha⟩
  refine ⟨⟨level h,level_lip h,fun x hx => (level_zero h x).mpr hx,?_,?_⟩⟩
  · intro y hy
    obtain ⟨u,hu,he⟩ := level_eq h y
    rw [he]
    have := gap.2 u hu y hy
    omega
  · intro i hi his
    exact level_count h i hi w (hc i hi (by omega))

variable {l p : ℕ}

def Strip.reverse (P : Strip Λ A C l p) : Strip Λ C A l p where
  level x := l+1-P.level x
  lip x y := by
    have h := P.lip y x
    rw [Λ.distance_symm y x] at h
    omega
  start x hx := by have := P.stop _ hx; omega
  stop x hx := by rw [P.start _ hx]; omega
  width i hi hi' := by
    apply le_trans _ (P.width (l+1-i) (by omega) (by omega))
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    omega

def Strip.widen (P : Strip Λ A C l p) {p' : ℕ} (h : p ≤ p') : Strip Λ A C l p' :=
  {P with width := fun i hi hi' => (P.width i hi hi').trans h}

end ThermalSeparability
