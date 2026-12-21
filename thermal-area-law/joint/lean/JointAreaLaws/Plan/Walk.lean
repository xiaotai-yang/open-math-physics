import JointAreaLaws.Router.Information
import JointAreaLaws.Plane.Corner

/-! Rectilinear paths with one horizontal segment at a prescribed height. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Point := ℕ × ℕ
def dist (a b : Point) := Nat.dist a.1 b.1 + Nat.dist a.2 b.2
def walk (x y t : ℕ) := if x ≤ y then x+t else x-t

@[simp] theorem walk_zero (x y : ℕ) : walk x y 0 = x := by simp [walk]
@[simp] theorem walk_last (x y : ℕ) : walk x y (Nat.dist x y) = y := by
  unfold walk Nat.dist;split <;> omega

theorem walk_range {x y t : ℕ} (h : t ≤ Nat.dist x y) :
    min x y ≤ walk x y t ∧ walk x y t ≤ max x y := by
  unfold walk;unfold Nat.dist at h;split <;> omega

theorem walk_step (x y t : ℕ) : Nat.dist (walk x y t) (walk x y (t+1)) ≤ 1 := by
  unfold walk Nat.dist;split <;> omega

theorem walk_inj {x y t u : ℕ} (ht : t ≤ Nat.dist x y) (hu : u ≤ Nat.dist x y)
    (h : walk x y t = walk x y u) : t = u := by
  unfold Nat.dist at ht hu
  unfold walk at h;split at h <;> omega

structure Route where
  a : Point
  b : Point
  height : ℕ
  rise : a.2 ≤ height

namespace Route
variable (W : Route)

def d1 := W.height - W.a.2
def d2 := Nat.dist W.a.1 W.b.1
def d3 := Nat.dist W.height W.b.2
def n := W.d1 + W.d2 + W.d3

def path (t : ℕ) : Point :=
  if t ≤ W.d1 then (W.a.1,W.a.2+t) else
  if t ≤ W.d1 + W.d2 then (walk W.a.1 W.b.1 (t-W.d1),W.height) else
    (W.b.1,walk W.height W.b.2 (t-(W.d1+W.d2)))

variable {W} {t u : ℕ}

theorem first_part (h : t ≤ W.d1) : W.path t = (W.a.1,W.a.2+t) := if_pos h

theorem middle_part (hl : W.d1 ≤ t) (hu : t ≤ W.d1 + W.d2) :
    W.path t = (walk W.a.1 W.b.1 (t-W.d1),W.height) := by
  unfold path
  split
  · have he : t = W.d1 := by omega
    rw [he,Nat.sub_self,walk_zero,d1,Nat.add_sub_of_le W.rise]
  rfl

theorem final_part (hl : W.d1 + W.d2 ≤ t) :
    W.path t = (W.b.1,walk W.height W.b.2 (t-(W.d1+W.d2))) := by
  by_cases h : t ≤ W.d1 + W.d2
  · have he : t = W.d1 + W.d2 := by omega
    rw [middle_part (by omega) h,he,Nat.sub_self,walk_zero,Nat.add_sub_cancel_left,d2,walk_last]
  rw [path,if_neg (by omega),if_neg h]

@[simp] theorem start (W : Route) : W.path 0 = W.a := by rw [first_part (by omega)];simp
@[simp] theorem stop (W : Route) : W.path W.n = W.b := by
  rw [n,final_part (by omega),Nat.add_sub_cancel_left,d3,walk_last]

theorem move (W : Route) (t : ℕ) : dist (W.path t) (W.path (t+1)) ≤ 1 := by
  by_cases h : t < W.d1
  · rw [first_part (by omega),first_part (by omega)]
    simp [dist,Nat.dist];omega
  by_cases hh : t < W.d1+W.d2
  · rw [middle_part (by omega) (by omega),middle_part (by omega) (by omega)]
    rw [show t+1-W.d1 = t-W.d1+1 by omega]
    simpa [dist] using walk_step W.a.1 W.b.1 (t-W.d1)
  rw [final_part (by omega),final_part (by omega)]
  rw [show t+1-(W.d1+W.d2) = t-(W.d1+W.d2)+1 by omega]
  simpa [dist] using walk_step W.height W.b.2 (t-(W.d1+W.d2))

inductive Piece | rise | across | drop
  deriving DecidableEq, Fintype

def part (W : Route) (t : ℕ) :=
  if t ≤ W.d1 then Piece.rise else if t ≤ W.d1 + W.d2 then Piece.across else Piece.drop

theorem rise_iff : W.part t = .rise ↔ t ≤ W.d1 := by unfold part;split_ifs <;> simp_all
theorem across_iff : W.part t = .across ↔ W.d1 < t ∧ t ≤ W.d1 + W.d2 := by
  unfold part;split_ifs <;> simp_all
theorem drop_iff : W.part t = .drop ↔ W.d1 + W.d2 < t := by
  unfold part;split_ifs <;> simp <;> omega

theorem unique (ht : t ≤ W.n) (hu : u ≤ W.n) (hp : W.part t = W.part u)
    (he : W.path t = W.path u) : t = u := by
  unfold n at ht hu
  cases h : W.part u with
  | rise =>
    rw [first_part (rise_iff.mp (hp.trans h)),first_part (rise_iff.mp h)] at he
    exact Nat.add_left_cancel (Prod.mk.inj he).2
  | across =>
    obtain ⟨h₁,h₂⟩ := across_iff.mp (hp.trans h)
    obtain ⟨h₃,h₄⟩ := across_iff.mp h
    rw [middle_part h₁.le h₂,middle_part h₃.le h₄] at he
    have hf := walk_inj (by change t-W.d1 ≤ W.d2;omega)
      (by change u-W.d1 ≤ W.d2;omega) (Prod.mk.inj he).1
    omega
  | drop =>
    have h₁ := drop_iff.mp (hp.trans h)
    have h₂ := drop_iff.mp h
    rw [final_part h₁.le,final_part h₂.le] at he
    have hf := walk_inj (by change t-(W.d1+W.d2) ≤ W.d3;omega)
      (by change u-(W.d1+W.d2) ≤ W.d3;omega) (Prod.mk.inj he).2
    omega

end Route

end JointAreaLaws.Plan
