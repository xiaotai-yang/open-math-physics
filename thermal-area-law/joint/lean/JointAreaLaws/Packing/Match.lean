import JointAreaLaws.Packing.Switch

/-! Matching a pair of padded basis letters. This separates the auxiliary equality test from the original matrix-unit conditions. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower
variable {d R k m p : ℕ}

open scoped Classical in
def test (q i a b : ℕ) (active : Prop) (x y : Glyph d) :=
  x.val/q = y.val/q ∧
    (if _ : active then axis d a i = x.val % q ∧ axis d b i = y.val % q
    else x.val % q = y.val % q)

variable (Λ : Box 1 d) (l : List ℕ) (u : Pairing d p)

def agree (z : Slot R k m) :=
  test (d := d) (sizeAt Λ z) (prior l (source Λ.length z.1 z.2)) u.1 u.2 (marked Λ.length l z)

theorem switch_entry (z : Slot R k m) (x y : Glyph d) :
    switch Λ l u z x y = truth (agree Λ l u z x y) := by
  by_cases he : marked Λ.length l z
  · simp [switch,he,gate,agree,test,passes]
  have ht : x = y ↔ x.val / sizeAt Λ z = y.val / sizeAt Λ z ∧
      x.val % sizeAt Λ z = y.val % sizeAt Λ z := by
    constructor
    · rintro rfl;exact ⟨rfl,rfl⟩
    rintro ⟨h₁,h₂⟩
    apply Fin.ext
    rw [← Nat.mod_add_div x.val (sizeAt Λ z),h₁,h₂,Nat.mod_add_div]
  by_cases hx : x = y <;> simp [switch,he,agree,test,← ht,hx]

variable (h : Shape R k Λ.length m) (Z : Λ.Region) (x y : Padded d R k m)

def checkSite (i : Λ.Point) :=
  if i ∈ Z then
    axis d u.1 (prior (sites Z) (pos i)) = ((layout Λ h x).1 i).val ∧
    axis d u.2 (prior (sites Z) (pos i)) = ((layout Λ h y).1 i).val
  else (layout Λ h x).1 i = (layout Λ h y).1 i

def ok (z : Slot R k m) :=
  agree Λ (sites Z) u z (digitMap _ _ _ _ x z) (digitMap _ _ _ _ y z)

theorem marked_at (i : Λ.Point) : marked Λ.length (sites Z) (h.place (i 0)) ↔ i ∈ Z := by
  rw [marked,and_iff_right (h.assigned _).1,(h.assigned _).2,mem_sites]
  exact ⟨fun ⟨y,hy,he⟩ => pos_injective Λ (a₁ := y) (a₂ := i) he ▸ hy,
    fun hi => ⟨i,hi,rfl⟩⟩

theorem placed (i : Λ.Point) : ok Λ u Z x y (h.place (i 0)) ↔
    (((layout Λ h x).2 (h.place (i 0)).1 (h.place (i 0)).2 =
      (layout Λ h y).2 (h.place (i 0)).1 (h.place (i 0)).2) ∧ checkSite Λ u h Z x y i) := by
  by_cases hi : i ∈ Z
  · have ht := (marked_at Λ h Z i).mpr hi
    simp only [ok,agree,test,dif_pos ht,checkSite,if_pos hi,Fin.ext_iff,layout_aux,
      layout_digit,(h.assigned _).2]
    rfl
  have ht := mt (marked_at Λ h Z i).mp hi
  simp only [ok,agree,test,dif_neg ht,checkSite,if_neg hi,Fin.ext_iff,layout_aux,layout_digit]
  rfl

theorem unplaced {j : Fin m} {t : Local R k} (hs : ¬ used Λ.length j t) :
    ok Λ u Z x y (j,t) ↔ (layout Λ h x).2 j t = (layout Λ h y).2 j t := by
  have ht : ¬ marked Λ.length (sites Z) (j,t) := fun hn => hs hn.1
  have he : sizeAt Λ (j,t) = 1 := by unfold sizeAt;rw [dif_neg hs]
  simp only [ok,agree,test,dif_neg ht,he,Nat.mod_one,and_true,Fin.ext_iff,layout_aux]
  rfl

theorem all_ok : (∀ z,ok Λ u Z x y z) ↔
    select Z u (layout Λ h x).1 (layout Λ h y).1 ∧ (layout Λ h x).2 = (layout Λ h y).2 := by
  constructor
  · intro hv
    refine ⟨fun i => ((placed Λ u h Z x y i).mp (hv _)).2,?_⟩
    funext j t
    by_cases hs : used Λ.length j t
    · let i := Λ.site ⟨source Λ.length j t,hs.2⟩
      have he : h.place (i 0) = (j,t) := h.back hs
      have ht := ((placed Λ u h Z x y i).mp (hv _)).1
      rw [he] at ht;exact ht
    exact (unplaced Λ u h Z x y hs).mp (hv _)
  rintro ⟨hu,he⟩ ⟨j,t⟩
  by_cases hs : used Λ.length j t
  · let i := Λ.site ⟨source Λ.length j t,hs.2⟩
    have ht : h.place (i 0) = (j,t) := h.back hs
    rw [← ht];exact (placed Λ u h Z x y i).mpr ⟨by rw [he],hu i⟩
  apply (unplaced Λ u h Z x y hs).mpr;rw [he]


end JointAreaLaws.Packing
