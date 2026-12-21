import JointAreaLaws.Tree.Binary

/-! Exact capacities and a telescoping identity for observables on
successive layers. -/
noncomputable section
namespace JointAreaLaws.Tree
open Real Finset
variable {m : ℕ}

def routes (v : Node m) (i : Key m) (e : Branch m) := parent e = v ∧ i e.1 = color e

theorem sum_child (f : Node m → ℝ) :
    ∑ e : Branch m,f (child e) =
    ∑ d : Fin m, ∑ p : Key d.succ.val, f ⟨d.succ,p⟩ := sum_levels _

theorem sum_inner (f : Node m → ℝ) :
    ∑ u,f u = (∑ d : Fin m, ∑ p : Key d.castSucc.val, f ⟨d.castSucc,p⟩) +
      ∑ i,f (leaf i) := by
  rw [Fintype.sum_sigma,Fin.sum_univ_castSucc];rfl

theorem sum_sides (f : Node m → Bool → ℝ) :
    ∑ e : Branch m, f (parent e) (color e) =
      ∑ d : Fin m, ∑ p : Key d.castSucc.val, (f ⟨d.castSucc,p⟩ true + f ⟨d.castSucc,p⟩ false) := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun d _ => by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun p _ => Fintype.sum_bool _

def weight (u : Node m) := (2:ℝ)^depth u
def quota (s : ℝ) (u : Node m) := s / weight u

theorem weight_pos (u : Node m) : 0 < weight u := by unfold weight;positivity
theorem weight_ge (u : Node m) : 1 ≤ weight u := one_le_pow₀ (by norm_num)
@[simp] theorem weight_root (m : ℕ) : weight (root m) = 1 := by simp [weight]
@[simp] theorem weight_leaf (i : Key m) : weight (leaf i) = (2:ℝ)^m := by simp [weight]
theorem weight_child (e : Branch m) : weight (child e) = weight (parent e) * 2 := by
  simp [weight,pow_succ]

theorem quota_ge {s : ℝ} (hs : 0 ≤ s) (u : Node m) : 0 ≤ quota s u :=
  div_nonneg hs (weight_pos _).le

theorem quota_pos {s : ℝ} (hs : 0 < s) (u : Node m) : 0 < quota s u :=
  div_pos hs (weight_pos _)

theorem half_quota (e : Branch m) (s : ℝ) : 2*quota s (child e) = quota s (parent e) := by
  rw [quota,quota,weight_child]
  field_simp [(weight_pos _).ne']

theorem total_quota (s : ℝ) (m : ℕ) :
    ∑ u : Node m,quota s u = ((m:ℝ)+1)*s := by
  rw [Fintype.sum_sigma]
  have h (d : Fin (m+1)) : ∑ p : Key d.val,quota s (⟨d,p⟩ : Node m) = s := by
    change (∑ _p : Key d.val, s / (2:ℝ)^d.val) = _
    rw [sum_const,card_univ,nsmul_eq_mul,key_card]
    push_cast
    field_simp
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem count_nodes (m : ℕ) : Fintype.card (Node m)+1 = 2^(m+1) := by
  rw [Fintype.card_sigma]
  simp only [key_card,Fin.sum_univ_eq_sum_range]
  have h (r : ℕ) : ∑ j ∈ range r, 2^j + 1 = 2^r := by
    induction r with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ];omega
  exact h _

theorem quota_telescope (s : ℝ) (v : Node m → ℝ) (f : Node m → Bool → ℝ)
    (hf : ∀ u,f u true + f u false = v u) :
    (∑ e : Branch m, (quota s (child e)*v (child e) -
      quota s (parent e)*f (parent e) (color e))) =
      (s / 2^m)*∑ i, v (leaf i) - s*v (root m) := by
  rw [sum_sub_distrib,sum_sides (fun u b => quota s u*f u b)]
  have he := sum_nodes (m := m) (fun u => quota s u*v u)
  rw [sum_inner] at he
  simp only [← mul_add,hf]
  simp only [quota,weight_root,weight_leaf,div_one,← mul_sum] at he ⊢
  linarith

end JointAreaLaws.Tree
