import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Finite rectangular spin systems. The two offsets by one below enforce nonempty
sides and nonzero on-site dimensions while allowing singleton sites and axes.
No translation invariance, uniform site dimension or regularity of cuts is assumed.
-/
namespace JointAreaLaws

abbrev Site {D : ℕ} (side : Fin D → ℕ) := (i : Fin D) → Fin (side i + 1)

structure Box (D d : ℕ) where
  side : Fin D → ℕ
  spin : Site side → ℕ
  bound : ∀ i, spin i + 1 ≤ d

namespace Box

variable {D d : ℕ} (Λ : Box D d)

abbrev Point := Site Λ.side
abbrev Region := Finset Λ.Point
abbrev Config := (i : Λ.Point) → Fin (Λ.spin i + 1)
abbrev Basis (A : Λ.Region) := (i : ↥A) → Fin (Λ.spin i.val + 1)

/-- The tensor-product identification, oriented from the split to the full basis. -/
def split (A : Λ.Region) : Λ.Basis A × Λ.Basis Aᶜ ≃ Λ.Config where
  toFun uv i := if h : i ∈ A then uv.1 ⟨i,h⟩ else uv.2 ⟨i, Finset.mem_compl.mpr h⟩
  invFun w := (fun i => w i.val, fun i => w i.val)
  left_inv uv := by
    apply Prod.ext
    · funext i
      exact dif_pos i.property
    · funext i
      exact dif_neg (Finset.mem_compl.mp i.property)
  right_inv w := by
    funext i
    simp

def distance (x y : Λ.Point) : ℕ := ∑ i, Nat.dist (x i).val (y i).val

/-- Each undirected crossing edge is counted exactly once, from the inside. -/
def boundary (A : Λ.Region) : ℕ :=
  (Finset.univ.filter fun e : Λ.Point × Λ.Point =>
    e.1 ∈ A ∧ e.2 ∉ A ∧ Λ.distance e.1 e.2 = 1).card

/-- An attained minimum in the full box. Empty outer regions give zero
conditional information and are treated separately from finite distances. -/
def Gap (A C : Λ.Region) (r : ℕ) : Prop :=
  (∃ x ∈ A, ∃ y ∈ C, Λ.distance x y = r) ∧
  ∀ x ∈ A, ∀ y ∈ C, r ≤ Λ.distance x y

def InRange (Z : Λ.Region) (R : ℕ) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, Λ.distance x y ≤ R

def Square (Λ : Box 2 d) (A : Λ.Region) : Prop :=
  ∃ (lo : Fin 2 → ℕ) (s : ℕ), 0 < s ∧
    (∀ i, lo i + s ≤ Λ.side i + 1) ∧
    ∀ x, x ∈ A ↔ ∀ i, lo i ≤ (x i).val ∧ (x i).val < lo i + s

def length (Λ : Box 1 d) : ℕ := Λ.side 0 + 1

def initial (Λ : Box 1 d) (k : ℕ) : Λ.Region :=
  Finset.univ.filter fun x => (x 0).val < k

theorem gap_unique {A C : Λ.Region} {r s : ℕ}
    (hr : Λ.Gap A C r) (hs : Λ.Gap A C s) : r = s := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hr.1
  obtain ⟨z,hz,w,hw,hzw⟩ := hs.1
  exact le_antisymm (hzw ▸ hr.2 z hz w hw) (hxy ▸ hs.2 x hx y hy)

end Box
end JointAreaLaws
