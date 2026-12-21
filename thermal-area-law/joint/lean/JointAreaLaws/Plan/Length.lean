import JointAreaLaws.Plan.Bands

/-! The length of a routed interaction times its traffic is uniformly controlled across the levels. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {m n s : ℕ}

theorem along (r : Copies m) (u : Node m) (i : Pos m) :
    treeCol r u i < band m (depth u) := by
  refine (tree_range _ _ _).trans_le ?_
  rw [band,mul_comm]
  exact Nat.mul_le_mul_right _ (le_trans (by omega) (scale_le _))

theorem next_width (r : Copies m) (v : Tree.Branch m) (i : Pos m) :
    treeCol r (child v) i < band m v.1.val := by
  refine (tree_range _ _ _).trans_le ?_
  rw [depth_child,layer,pow_succ,band]
  calc
    _ = 2*(m+1)*layer m v.1.val := by unfold layer;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (scale_le m)

theorem begin_x (n s : ℕ) (e : Trace m) : (begins n s e).1 < band m (depthAt e) := by
  rcases e with ⟨⟨r,v,i|i⟩,u⟩
  · exact along r (parent v) (order (link v : Edge m n) i)
  exact along r (parent v) (order (link v : Edge m n) i.castSucc)

theorem end_x (n s : ℕ) (e : Trace m) : (ends n s e).1 < band m (depthAt e) := by
  rcases e with ⟨⟨r,v,i|i⟩,u⟩
  · exact next_width r v (order (link v : Edge m n) i)
  exact along r (parent v) (order (link v : Edge m n) i.succ)

theorem length_lower (n s : ℕ) (e : Trace m) :
    layer m (depthAt e) ≤ duration n s e + 1 := by
  have h : (route n s e).d1 = layer m (depthAt e)+laneId e := by
    rw [Route.d1,route];dsimp only;rw [begin_y,crossY];omega
  rw [duration,Route.n,h];omega

theorem length_upper (n s : ℕ) (e : Trace m) :
    duration n s e + 1 ≤ 4 * band m (depthAt e) := by
  have ht := cross_hi s e
  rw [row_succ] at ht
  have hh := cross_lo s e
  have h₁ : (route n s e).d1 ≤ band m (depthAt e) := by
    change crossY s e - (begins n s e).2 ≤ _
    rw [begin_y];omega
  have h₂ : (route n s e).d2 ≤ band m (depthAt e) := by
    change Nat.dist (begins n s e).1 (ends n s e).1 ≤ _
    have hx := begin_x n s e
    have hy := end_x n s e
    unfold Nat.dist;omega
  have h₃ : (route n s e).d3 ≤ band m (depthAt e) := by
    change Nat.dist (crossY s e) (ends n s e).2 ≤ _
    rw [end_y,row_succ];unfold Nat.dist;split <;> omega
  have h := band_pos m (depthAt e)
  rw [duration,Route.n];omega

theorem product_exact (n : ℕ) (e : Trace m) :
    (layer m (depthAt e):ℝ) * traffic n e.1 = N m * amount n := by
  change ((N m * 2^(depth (parent e.1.2.1)):ℕ):ℝ) *
    (amount n / (2:ℝ)^depth (parent e.1.2.1)) = _
  push_cast
  field_simp

theorem product_bounds (n s : ℕ) (e : Trace m) :
    N m * amount n ≤ ((duration n s e:ℝ)+1) * traffic n e.1 ∧
    ((duration n s e:ℝ)+1) * traffic n e.1 ≤ 4*scaleX m*(N m * amount n) := by
  have ht : 0 ≤ traffic n e.1 := quota_ge (amount_pos _).le _
  rw [← product_exact n e]
  constructor
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast length_lower n s e) ht
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ht
  have hh := length_upper n s e
  rw [band,← mul_assoc] at hh;exact_mod_cast hh

theorem traffic_pos (n : ℕ) (e : Trace m) : 0 < traffic n e.1 := quota_pos (amount_pos _) _

theorem traffic_floor (n : ℕ) (e : Trace m) :
    amount n / N m ≤ traffic n e.1 := by
  apply div_le_div_of_nonneg_left (amount_pos _).le (weight_pos _)
  rw [Tree.weight,depth_parent,N,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) e.1.2.1.1.isLt.le


end JointAreaLaws.Plan
