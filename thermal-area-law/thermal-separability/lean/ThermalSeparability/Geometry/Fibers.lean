import ThermalSeparability.Geometry.Levels

/-!
A transverse position and a sign determine a point of a distance sphere.
If there are many transverse positions and many slices, a monochromatic
line and a monochromatic slice give the small-volume alternative.
-/
namespace ThermalSeparability
open JointAreaLaws Finset

variable {D d r : ℕ} {Λ : Box D d} {A C : Λ.Region}

def base (Λ : Box D d) (i : Fin D) (x : Λ.Point) := Function.update x i 0

def transverse (Λ : Box D d) (i : Fin D) := univ.image (base Λ i)

theorem base_iff (i : Fin D) (x y : Λ.Point) :
    base Λ i x = base Λ i y ↔ ∀ j, j ≠ i → x j = y j := by
  constructor
  · intro h j hj
    simpa [base,Function.update_of_ne hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j = i
    · subst j; simp [base]
    · simp [base, Function.update_of_ne hj, h j hj]

theorem base_unique (i : Fin D) {x y : Λ.Point} (hp : base Λ i x = base Λ i y)
    (hc : x i = y i) : x = y := by
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ hc
  · exact (base_iff i x y).mp hp j hj

theorem sphere_width (i : Fin D) (z : Λ.Point) (m : ℕ) :
    (sphere Λ z m).card ≤ (transverse Λ i).card * 2 := by
  let code (x : Λ.Point) := (base Λ i x,decide ((x i).val ≤ (z i).val))
  have h : Set.MapsTo code ↑(sphere Λ z m)
      ↑(transverse Λ i ×ˢ (univ : Finset Bool)) :=
    fun x _ => mem_product.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩,mem_univ _⟩
  refine (card_le_card_of_injOn code h ?_).trans_eq (by rw [card_product]; simp)
  intro x hx y hy he
  have hp : base Λ i x = base Λ i y := congrArg Prod.fst he
  have ht : (x i).val ≤ (z i).val ↔ (y i).val ≤ (z i).val := by
    simpa [code] using congrArg Prod.snd he
  have hdist : Λ.distance z x = Λ.distance z y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have heq : ∑ j ∈ univ.erase i, Nat.dist (z j).val (x j).val =
      ∑ j ∈ univ.erase i, Nat.dist (z j).val (y j).val :=
    sum_congr rfl fun j hj => by rw [(base_iff i _ _).mp hp j (mem_erase.mp hj).1]
  rw [Box.distance,Box.distance, ← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun j => Nat.dist (z j).val (y j).val) (mem_univ i),heq] at hdist
  apply base_unique i hp
  apply Fin.ext
  have hdist' := Nat.add_left_cancel hdist
  unfold Nat.dist at hdist'
  omega

theorem same_color {α : Type} [DecidableEq α] (f : Λ.Point → α)
    (hc : ∀ u v w, Λ.distance u w + Λ.distance w v = Λ.distance u v →
      f u = f v → f u = f w) {x y : Λ.Point}
    (h : f x = f y) (ha : f x ∉ (inner Λ A).image f) :
    x ∈ A ↔ y ∈ A := by
  constructor
  · intro hx
    by_contra hy
    obtain ⟨z,hz,hd⟩ := closest_boundary hx hy
    exact ha (mem_image.mpr ⟨z,hz,(hc _ _ _ hd h).symm⟩)
  · intro hy
    by_contra hx
    obtain ⟨z,hz,hd⟩ := closest_boundary hy hx
    exact ha (mem_image.mpr ⟨z,hz,((hc _ _ _ hd h.symm).symm.trans h.symm)⟩)

theorem large_cross (i : Fin D)
    (hax : (inner Λ A).card < Λ.side i + 1)
    (htr : (inner Λ A).card < (transverse Λ i).card)
    (dis : Disjoint A C) : min A.card C.card ≤ (inner Λ A).card^2 := by
  let row (x : Λ.Point) := x i
  let col := base Λ i
  let rows := (inner Λ A).image row
  let cols := (inner Λ A).image col
  have hr : rows.card < (univ : Finset (Fin (Λ.side i + 1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt hax
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hr
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card (show cols.card <
    (transverse Λ i).card from card_image_le.trans_lt htr)
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  let put (x : Λ.Point) (s : Fin (Λ.side i+1)) := Function.update x i s
  have pr (x s) : row (put x s) = s := Function.update_self _ _ _
  have pc (x s) : col (put x s) = col x :=
    (base_iff i _ _).mpr fun j hj => Function.update_of_ne hj _ _
  let o := put u t
  have cr {x y : Λ.Point} := same_color (x := x) (y := y) (A := A) row (fun _ _ _ h he => constant_coord h i he)
  have cc {x y : Λ.Point} := same_color (x := x) (y := y) (A := A) col (by
    intro x y z h he
    exact (base_iff i _ _).mpr fun j hj =>
      constant_coord h j ((base_iff i _ _).mp he j hj))
  have ho : row o ∉ rows := by rw [show row o = t from pr _ _]; exact ht
  have ho' : col o ∉ cols := by rw [show col o = col u from pc _ _]; exact hb'
  have colorR (x : Λ.Point) (h : row x ∉ rows) : x ∈ A ↔ o ∈ A := by
    have e : col (put u (row x)) = col o := (pc _ _).trans (pc _ _).symm
    exact (cr (pr u (row x)).symm h).trans (cc e.symm ho').symm
  have colorC (x : Λ.Point) (h : col x ∉ cols) : x ∈ A ↔ o ∈ A := by
    have e : row (put x t) = row o := (pr _ _).trans (pr _ _).symm
    exact (cc (pc x t).symm h).trans (cr e.symm ho).symm
  let S := if o ∈ A then C else A
  have hm : min A.card C.card ≤ S.card := by
    unfold S
    split <;> omega
  have he (x : Λ.Point) (hx : x ∈ S) : ¬(x ∈ A ↔ o ∈ A) := by
    intro he
    unfold S at hx
    split at hx
    · rename_i hp
      exact disjoint_left.mp dis (he.mpr hp) hx
    · rename_i hp
      exact hp (he.mp hx)
  apply hm.trans
  have hcode : Set.MapsTo (fun x => (row x, col x)) ↑S ↑(rows ×ˢ cols) := by
    intro x hx
    refine mem_product.mpr ⟨?_,?_⟩
    · exact Classical.byContradiction fun hn => he x hx (colorR x hn)
    · exact Classical.byContradiction fun hn => he x hx (colorC x hn)
  apply (card_le_card_of_injOn _ hcode (fun _ _ _ _ h =>
    base_unique i (congrArg Prod.snd h) (congrArg Prod.fst h))).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul card_image_le card_image_le

theorem long_axis (gap : Λ.Gap A C r) {a : ℕ} (hr : D*a < r) :
    ∃ i, a < Λ.side i + 1 := by
  obtain ⟨x,_,y,_,he⟩ := gap.1
  by_contra! hn
  have hh : Λ.distance x y ≤ D*a := by
    rw [Box.distance]
    calc
      _ ≤ ∑ _ : Fin D, a := sum_le_sum fun i _ => by
        have := hn i
        unfold Nat.dist
        omega
      _ = _ := by simp
  omega

end ThermalSeparability
