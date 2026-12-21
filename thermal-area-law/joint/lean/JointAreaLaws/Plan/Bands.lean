import JointAreaLaws.Plan.Data

/-! An injective assignment of horizontal lanes inside each level band. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {m n s : ℕ}

def depthAt (e : Trace m) := e.1.2.1.1.val
theorem depth_lt (e : Trace m) : depthAt e < m := e.1.2.1.1.isLt

abbrev Lanes (m j : ℕ) := Copies m × (Key j × Bool) × Bridge m × Cells.Piece siteDim

def laneId (e : Trace m) : ℕ :=
  rank (show Lanes m (depthAt e) from (e.1.1,e.1.2.1.2,e.1.2.2,e.2))

theorem lane_unique {a b : Trace m} (hd : depthAt a = depthAt b) (hr : laneId a = laneId b) :
    a = b := by
  rcases a with ⟨⟨r,⟨i,u⟩,a⟩,x⟩
  rcases b with ⟨⟨w,⟨j,v⟩,b⟩,y⟩
  have he : i = j := Fin.ext hd
  subst j
  have ht : (r,u,a,x) = (w,v,b,y) := rank_inj hr
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ht
  rfl

theorem lanes_card (m j : ℕ) :
    Fintype.card (Lanes m j) = (2*((m+1)+m)*width siteDim)*layer m j := by
  simp only [Lanes,Fintype.card_prod,Copies,key_card,Bridge,Fintype.card_sum,Pos,
    Fintype.card_fin,Fintype.card_bool,Cells.Piece,layer,N];ring

theorem scale_room (m : ℕ) : 1+2*((m+1)+m)*width siteDim ≤ scaleX m := by
  unfold scaleX
  nlinarith [Nat.zero_le (m*width siteDim)]

theorem lane_lt (e : Trace m) :
    layer m (depthAt e) + laneId e < band m (depthAt e) := by
  have he : laneId e < Fintype.card (Lanes m (depthAt e)) := rank_lt _
  rw [lanes_card] at he
  have hh := Nat.mul_le_mul_right (layer m (depthAt e)) (scale_room m)
  rw [Nat.add_mul,one_mul] at hh
  unfold band;omega

def crossY (s : ℕ) (e : Trace m) := row m s (depthAt e) + layer m (depthAt e) + laneId e

theorem cross_lo (s : ℕ) (e : Trace m) : row m s (depthAt e) < crossY s e := by
  unfold crossY;have := layer_pos m (depthAt e);omega
theorem cross_hi (s : ℕ) (e : Trace m) : crossY s e < row m s (depthAt e + 1) := by
  rw [crossY,row_succ,add_assoc];exact Nat.add_lt_add_left (lane_lt e) _

theorem left_band {d j z : ℕ} (h₁ : row m s d ≤ z) (h₂ : z < row m s (d+1))
    (g₁ : row m s j ≤ z) (g₂ : z < row m s (j+1)) : d = j := by
  have hu := (row_strict m s).lt_iff_lt.mp (h₁.trans_lt g₂)
  have hv := (row_strict m s).lt_iff_lt.mp (g₁.trans_lt h₂)
  omega

theorem right_band {d j z : ℕ} (h₁ : row m s d < z) (h₂ : z ≤ row m s (d+1))
    (g₁ : row m s j < z) (g₂ : z ≤ row m s (j+1)) : d = j := by
  have hu := (row_strict m s).lt_iff_lt.mp (h₁.trans_le g₂)
  have hv := (row_strict m s).lt_iff_lt.mp (g₁.trans_le h₂)
  omega

theorem unique_height (s : ℕ) : Function.Injective (crossY (m := m) s) := by
  intro a b h
  have hd := left_band (cross_lo s a).le (cross_hi s a)
    ((cross_lo s b).le.trans_eq h.symm) (h.trans_lt (cross_hi s b))
  apply lane_unique hd
  rw [crossY,crossY,hd] at h;exact Nat.add_left_cancel h

def begins (n s : ℕ) (e : Trace m) := pos s (entryPoint n e.1)
def ends (n s : ℕ) (e : Trace m) := pos s (exitPoint n e.1)
def climbs (e : Trace m) := e.1.2.2.isLeft

theorem begin_y (n s : ℕ) (e : Trace m) : (begins n s e).2 = row m s (depthAt e) := by
  rcases e with ⟨⟨r,u,j|j⟩,x⟩ <;> rfl
theorem end_y (n s : ℕ) (e : Trace m) :
    (ends n s e).2 = if climbs e then row m s (depthAt e+1) else row m s (depthAt e) := by
  rcases e with ⟨⟨r,u,j|j⟩,x⟩ <;> rfl

def route (n s : ℕ) (e : Trace m) : Route where
  a := begins n s e
  b := ends n s e
  height := crossY s e
  rise := (begin_y n s e).trans_le (cross_lo s e).le

def duration (n s : ℕ) (e : Trace m) := (route n s e).n
def travel (n s : ℕ) (e : Trace m) (t : Fin (duration n s e+1)) := (route n s e).path t.val


end JointAreaLaws.Plan
