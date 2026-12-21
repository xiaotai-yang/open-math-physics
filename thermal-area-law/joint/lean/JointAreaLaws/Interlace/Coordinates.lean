import JointAreaLaws.Layers.Finish

/-! Space for many arrays in one square. Reserve a disjoint block of columns for each color and use the corresponding residue class of heights for its horizontal paths. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}

structure Color (m D : ℕ) where
  index : Fin D
  slots : m+1 ≤ D

namespace Color
variable (C : Color m D)

theorem pos (C : Color m D) : 0 < D := Fin.pos C.index

def column (C : Color m D) (x : ℕ) :=
  (x / (m+1) * D + C.index.val)*D + x % (m+1)

theorem column_at {u x : ℕ} (hx : x < m+1) :
    C.column (u*(m+1)+x) = (u*D+C.index.val)*D+x := by
  rw [column,Nat.mul_add_mod_self_right,mul_comm u,Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hx,Nat.add_zero,Nat.mod_eq_of_lt hx]

theorem column_tag (x : ℕ) : C.column x / D % D = C.index.val := by
  have hv := (Nat.mod_lt x (Nat.succ_pos m)).trans_le C.slots
  rw [column,mul_comm _ D,Nat.mul_add_div C.pos,Nat.div_eq_of_lt hv,Nat.add_zero,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt C.index.isLt]

theorem column_inj : Function.Injective C.column := by
  intro x y h
  have hv (z : ℕ) := (Nat.mod_lt z (Nat.succ_pos m)).trans_le C.slots
  obtain ⟨ha,hb⟩ := combine_unique (hv x) (hv y) h
  have ht := Nat.eq_of_mul_eq_mul_right C.pos (Nat.add_right_cancel ha)
  rw [← Nat.mod_add_div x (m+1),hb,ht,Nat.mod_add_div]

theorem column_bound {x a : ℕ} (h : x < a) : C.column x < a*D*D := by
  exact combine_lt (combine_lt ((Nat.div_le_self x (m+1)).trans_lt h) C.index.isLt)
    ((Nat.mod_lt x (Nat.succ_pos m)).trans_le C.slots)

theorem store (r : Copies m) (i : Pos m) : C.column (col r i) < N m*D*D := by
  rw [col,C.column_at i.isLt]
  exact combine_lt (combine_lt (key_lt r) C.index.isLt) (i.isLt.trans_le C.slots)

def spread (D s y : ℕ) := if y ≤ s then y else s+1 + (y-(s+1))*D

theorem base (D s : ℕ) : spread D s s = s := if_pos le_rfl
theorem root (D s : ℕ) : spread D s (s+1) = s+1 := by simp [spread]

theorem strict (h : 0 < D) (s : ℕ) : StrictMono (spread D s) := by
  intro x y hxy
  unfold spread
  split_ifs <;> first | omega | exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) h) _

def map (C : Color m D) (s : ℕ) (p : Point) := (C.column p.1,spread D s p.2)

theorem map_inj (s : ℕ) : Function.Injective (C.map s) := by
  intro x y h
  exact Prod.ext (C.column_inj (Prod.mk.inj h).1) ((strict C.pos s).injective (Prod.mk.inj h).2)

def line (D m s j : ℕ) := spread D s (row m s j)
def high (C : Color m D) (s : ℕ) (e : Trace m) := spread D s (crossY s e)+C.index.val

theorem line_strict (h : 0 < D) (m s : ℕ) : StrictMono (line D m s) :=
  (strict h s).comp (row_strict m s)

theorem line_gt (D m s j : ℕ) : s < line D m s j := by
  unfold line spread;rw [if_neg (row_gt _ _ _).not_ge];omega

theorem line_succ (D m s j : ℕ) :
    line D m s (j+1) = line D m s j + band m j*D := by
  unfold line spread
  rw [if_neg (row_gt m s (j+1)).not_ge,if_neg (row_gt m s j).not_ge,row_succ,
    show row m s j + band m j - (s+1) = row m s j - (s+1)+band m j by
      have := row_gt m s j;omega,add_mul];omega

theorem high_tag (s : ℕ) (e : Trace m) :
    (C.high s e - (s+1)) % D = C.index.val := by
  have he := (row_gt _ _ _).trans (cross_lo s e)
  rw [high,spread,if_neg he.not_ge,Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt C.index.isLt]

theorem high_inj (s : ℕ) : Function.Injective (C.high s) := by
  intro a b h
  exact unique_height _ ((strict C.pos s).injective (Nat.add_right_cancel h))

theorem high_lo (s : ℕ) (e : Trace m) :
    line D m s (depthAt e) < C.high s e :=
  lt_of_lt_of_le (strict C.pos s (cross_lo _ _)) (Nat.le_add_right _ _)

theorem high_hi (s : ℕ) (e : Trace m) :
    C.high s e < line D m s (depthAt e+1) := by
  have h₀ := (row_gt _ _ _).trans (cross_lo s e)
  have h₁ := cross_hi s e
  have ht : crossY s e - (s+1) < row m s (depthAt e+1) - (s+1) := by omega
  rw [high,line,spread,spread,if_neg h₀.not_ge,if_neg (row_gt _ _ _).not_ge,add_assoc]
  exact Nat.add_lt_add_left (combine_lt ht C.index.isLt) _
end Color


end JointAreaLaws.Interlace
