import JointAreaLaws.Model

/-! A square touching two sides of a rectangular box. The two exposed
faces account for exactly twice the side length in crossing edges. -/
namespace JointAreaLaws.Box
open Finset
variable {d : ℕ} (Λ : Box 2 d)

def point (x y : ℕ) (hx : x ≤ Λ.side 0) (hy : y ≤ Λ.side 1) : Λ.Point :=
  fun i => ⟨if i = 0 then x else y,by fin_cases i <;> simp <;> omega⟩

@[simp] theorem point_x {x y : ℕ} (hx : x ≤ Λ.side 0) (hy : y ≤ Λ.side 1) :
    (Λ.point x y hx hy 0).val = x := rfl
@[simp] theorem point_y {x y : ℕ} (hx : x ≤ Λ.side 0) (hy : y ≤ Λ.side 1) :
    (Λ.point x y hx hy 1).val = y := rfl

theorem point_ext {x y : Λ.Point} (hx : (x 0).val = (y 0).val) (hy : (x 1).val = (y 1).val) :
    x = y := by
  funext i;apply Fin.ext;fin_cases i
  · exact hx
  exact hy

theorem distance_two (x y : Λ.Point) :
    Λ.distance x y = Nat.dist (x 0).val (y 0).val + Nat.dist (x 1).val (y 1).val := by
  rw [distance,Fin.sum_univ_two]

def corner (s : ℕ) : Λ.Region :=
  univ.filter fun p => (p 0).val ≤ s ∧ (p 1).val ≤ s

@[simp] theorem corner_mem (s : ℕ) (x : Λ.Point) :
    x ∈ Λ.corner s ↔ (x 0).val ≤ s ∧ (x 1).val ≤ s := by simp [corner]

variable {Λ} {s : ℕ}

theorem corner_square (hx : s < Λ.side 0) (hy : s < Λ.side 1) : Λ.Square (Λ.corner s) := by
  refine ⟨fun _ => 0,s+1,Nat.succ_pos _,?_,?_⟩
  · intro i;fin_cases i
    · change 0+(s+1) ≤ Λ.side 0+1;omega
    change 0+(s+1) ≤ Λ.side 1+1;omega
  intro x
  simp only [corner_mem,Nat.zero_add,Nat.zero_le,true_and,Nat.lt_succ_iff]
  constructor
  · intro h i;fin_cases i
    · exact h.1
    exact h.2
  · exact fun h => ⟨h 0,h 1⟩

def crossing (hx : s < Λ.side 0) (hy : s < Λ.side 1) (e : Bool × Fin (s+1)) :
    Λ.Point × Λ.Point :=
  if e.1 then (Λ.point s e.2.val hx.le (by omega),Λ.point (s+1) e.2.val hx (by omega))
  else (Λ.point e.2.val s (by omega) hy.le,Λ.point e.2.val (s+1) (by omega) hy)

theorem corner_boundary (hx : s < Λ.side 0) (hy : s < Λ.side 1) :
    Λ.boundary (Λ.corner s) = 2*(s+1) := by
  have hi : Function.Injective (crossing hx hy) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have h₁ := congrArg (fun p => (p.2 0).val) h
    have h₂ := congrArg (fun p => (p.2 1).val) h
    cases a <;> cases b <;> simp [crossing,Fin.ext_iff] at h₁ h₂ ⊢ <;> omega
  have he : (univ.filter fun p : Λ.Point × Λ.Point =>
      p.1 ∈ Λ.corner s ∧ p.2 ∉ Λ.corner s ∧ Λ.distance p.1 p.2 = 1) =
      univ.image (crossing hx hy) := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_univ,true_and,mem_image,corner_mem,distance_two,Nat.dist]
    constructor
    · rintro ⟨h,k,g⟩
      by_cases e : s < (y 0).val
      · refine ⟨(true,⟨(x 1).val,by omega⟩),?_⟩
        simp only [crossing,if_true,Prod.mk.injEq]
        constructor <;> apply Λ.point_ext <;> simp only [point_x,point_y] <;> omega
      refine ⟨(false,⟨(x 0).val,by omega⟩),?_⟩
      simp only [crossing,Bool.false_eq_true,if_false,Prod.mk.injEq]
      constructor <;> apply Λ.point_ext <;> simp only [point_x,point_y] <;> omega
    rintro ⟨⟨b,i⟩,h⟩
    cases b <;> simp only [crossing,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> simp only [point_x,point_y] <;> omega
  rw [boundary,he,card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]

end JointAreaLaws.Box
