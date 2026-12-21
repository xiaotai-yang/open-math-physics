import JointAreaLaws.Clock.Charge

/-! Rates and total congestion. The stronger rate is retained for the
last edge leaving storage. Its own comparison only costs the weak rate. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Matrix Gibbs Equiv Real Tree
set_option synthInstance.maxSize 4096

variable {R : Type} {m n : ℕ}

def level : Vertex m n → ℝ
  | .inl _ => amount n ^ 2
  | .inr none => amount n
  | .inr (some u) => quota (amount n) u

def budget : Vertex m n → ℝ
  | .inl _ => 1
  | .inr none => amount n
  | .inr (some u) => quota (amount n) u

def rate (e : Edge m n) := level (src e)
def strong : Edge m n → Bool
  | .inl _ | .inr (.inl _) => true
  | _ => false

theorem one_amount (n : ℕ) : 1 ≤ amount n := by unfold amount;simp

theorem budget_pos (i : Vertex m n) : 0 < budget i := by
  rcases i with j|(_|u)
  · exact zero_lt_one
  · exact amount_pos _
  exact quota_pos (amount_pos _) _

theorem budget_one (h : 2^m ≤ n+1) (i : Vertex m n) : 1 ≤ budget i := by
  rcases i with j|(_|u)
  · exact le_rfl
  · exact one_amount _
  change 1 ≤ amount n / Tree.weight u
  rw [le_div_iff₀ (weight_pos _),one_mul,amount,Tree.weight]
  have hu : depth u ≤ m := Nat.le_of_lt_succ u.1.isLt
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans h

theorem budget_le_level (i : Vertex m n) : budget i ≤ level i := by
  rcases i with j|(_|u)
  · exact one_le_pow₀ (one_amount _)
  · exact le_rfl
  exact le_rfl

theorem level_pos (i : Vertex m n) : 0 < level i := (budget_pos i).trans_le (budget_le_level i)
theorem rate_pos (e : Edge m n) : 0 < rate e := level_pos _
theorem rate_one (h : 2^m ≤ n+1) (e : Edge m n) : 1 ≤ rate e :=
  (budget_one h (src e)).trans (budget_le_level _)

theorem rate_top (e : Edge m n) : rate e ≤ amount n ^ 2 := by
  have he : amount n ≤ amount n ^2 := le_self_pow₀ (one_amount n) (by decide)
  rcases e with i|(_|(_|u))
  · exact le_rfl
  · exact le_rfl
  · exact he
  exact (div_le_self (amount_pos _).le (weight_ge (parent u))).trans he

theorem dst_rate (e : Edge m n) : level (dst e) ≤ rate e := by
  rcases e with i|(_|(_|u))
  · exact le_rfl
  · exact le_self_pow₀ (one_amount n) (by decide)
  · change quota _ (root m) ≤ amount n;rw [quota,weight_root,div_one]
  change quota (amount n) (child u) ≤ quota (amount n) (parent u)
  rw [← half_quota]
  linarith [quota_pos (amount_pos n) (child u)]

theorem level_rate {e : Joint R m n} {v} (h : incident e v) : level v.2 ≤ rate e.2 := by
  rcases h with rfl|rfl
  · exact le_rfl
  exact dst_rate _

theorem cap_level {e : Joint R m n} {v} (h : incident e v) :
    capacityEdge e.2 ≤ 2 * level v.2 := by
  rcases h with rfl|rfl
  · change capacityEdge e.2 ≤ 2*rate e.2
    have he : capacityEdge e.2 ≤ rate e.2 := by
      rcases e with ⟨r,i|(_|(_|u))⟩ <;> first | exact le_rfl | exact le_self_pow₀ (one_amount n) (by decide)
    linarith [rate_pos e.2]
  change capacityEdge e.2 ≤ 2*level (dst e.2)
  rcases e with ⟨r,i|(_|(_|u))⟩
  · change amount n^2 ≤ 2*amount n^2;nlinarith
  · change amount n ≤ 2*amount n;linarith [amount_pos n]
  · change amount n ≤ 2*quota (amount n) (root m)
    rw [quota,weight_root,div_one];linarith [amount_pos n]
  exact (half_quota _ _).symm.le

theorem cap_near {e f : Joint R m n} (h : share e f) :
    capacityEdge e.2 ≤ 2*rate f.2 := by
  obtain ⟨v,hv,ht⟩ := h
  exact (cap_level hv).trans (mul_le_mul_of_nonneg_left (level_rate ht) (by norm_num))

theorem vertex_total (m n : ℕ) :
    ∑ i : Vertex m n,budget i = (m+3:ℝ)*amount n := by
  rw [sum_vertices]
  change (∑ _ : Fin (n+1),(1:ℝ)) + (amount n + ∑ i : Node m,quota (amount n) i) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,total_quota]
  unfold amount;push_cast;ring

variable [Fintype R] [DecidableEq R]

theorem congestion (v : Joint R m n → ℝ) (hv : ∀ i,0 ≤ v i) :
    ∑ e : Joint R m n,capacityEdge e.2 * ∑ f ∈ near e, v f ≤
      12*∑ f : Joint R m n,rate f.2*v f := by
  simp only [mul_sum,near,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_le_sum;intro f _
  let s := univ.filter fun e => share e f
  have he : s = near f := by
    ext i;rw [mem_near,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨share_symm,share_symm⟩
  rw [← sum_filter]
  apply le_trans (b := ∑ _ ∈ s,2*rate f.2*v f)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (cap_near (mem_filter.mp hi).2) (hv f)
  rw [sum_const,nsmul_eq_mul,he]
  have hk : ((near f).card:ℝ) ≤ 6 := by exact_mod_cast near_le f
  have hr := mul_nonneg (rate_pos f.2).le (hv f)
  linarith [mul_le_mul_of_nonneg_right hk hr]

end JointAreaLaws.Clock
