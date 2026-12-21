import JointAreaLaws.Clock.Terminal

/-! Reset an arbitrary clock to idle, with the same factor on all
memory configurations. No assumption is made on the remote clocks. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Real Finset Equiv Tree Lower
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

def awake (e : Joint R m n) (z : Raw R m n) := good z.1 e ∧ z.1 e ≠ idle m
instance (e : Joint R m n) (z) : Decidable (awake e z) := Classical.propDecidable _

def reset (q : ℝ) (e : Joint R m n) (v : Raw R m n → ℂ) (z : Raw R m n) :=
  if z.1 e = idle m then v z else
    if good z.1 e then (q:ℂ)*v (splice e (idle m) z) else 0

def expense (m : ℕ) := 1 + (Fintype.card (Stage m):ℝ)*length m^2

theorem stages (m : ℕ) : Fintype.card (Stage m) = 6*(m+1) := by
  simp [Stage,Pos,show Fintype.card Branch = 3 by decide];omega

theorem expense_ge (m : ℕ) : length m^2 ≤ expense m := by
  unfold expense;rw [stages];push_cast
  nlinarith [mul_nonneg (show (0:ℝ) ≤ m by positivity) (sq_nonneg (length m))]

theorem expense_one (m : ℕ) : 1 ≤ expense m := by unfold expense;exact le_add_of_nonneg_right (by positivity)

variable (e : Joint R m n) (v : Raw R m n → ℂ)

theorem awake_sum (F : Raw R m n → ℝ) :
    ∑ z with awake e z,F z = ∑ s : Stage m, ∑ z ∈ bases e, F (splice e (showStage s) z) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => splice e (showStage p.1) p.2)
  · rintro ⟨s,z⟩ h
    have he := (mem_bases.mp (mem_product.mp h).2).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [awake,good,splice,Function.update_self,free_update]
    exact ⟨⟨show_ok _,fun _ => he⟩,show_ne _⟩
  · rintro ⟨s,z⟩ h ⟨t,w⟩ k hw
    have he : s = t := by
      apply show_inj
      simpa only [splice_here] using congrArg (fun p : Raw R m n => p.1 e) hw
    subst t
    exact Prod.ext rfl (splice_inj (idle _) _ (mem_bases.mp (mem_product.mp h).2).1
      (mem_bases.mp (mem_product.mp k).2).1 hw)
  · intro z hz
    obtain ⟨h,ht⟩ := (mem_filter.mp hz).2
    obtain ⟨s,hs⟩ := (legal_decompose h.1).resolve_left ht
    refine ⟨(s,splice e (idle m) z),mem_product.mpr ⟨mem_univ _,mem_bases.mpr
      ⟨splice_here _ _ _,(free_update _ _ _).mpr (h.2 ht)⟩⟩,?_⟩
    change splice _ _ (splice _ _ _) = _
    rw [splice_twice,← hs,splice_self]
  · intros;rfl

theorem awake_splice (s : Stage m) {z} (hz : z ∈ bases e) :
    awake e (splice e (showStage s) z) := by
  simp only [awake,good,splice,Function.update_self,free_update]
  exact ⟨⟨show_ok _,fun _ => (mem_bases.mp hz).2⟩,show_ne _⟩

theorem reset_splice (q : ℝ) (s : Stage m) {z} (hz : z ∈ bases e) :
    reset q e v (splice e (showStage s) z) = (q:ℂ)*v z := by
  obtain ⟨h,k⟩ := awake_splice e s hz
  rw [reset,if_neg k,if_pos h,splice_twice,splice_back hz]

variable (hq : |q| ≤ 1)
include hq

theorem reset_cost :
    ∑ z,‖v z-reset q e v z‖^2 ≤ expense m * paid hq e v := by
  rw [← sum_filter_add_sum_filter_not univ (awake e),awake_sum,expense,add_mul,one_mul,add_comm (paid hq e v),mul_assoc]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun s _ => le_trans (le_of_eq ?_) (walk_cost hq e v s)
    apply sum_congr rfl
    intro z hz;rw [reset_splice e v q s hz,norm_sub_rev];rfl
  apply le_trans _ (penalty_le hq e v)
  rw [sum_filter]
  apply sum_le_sum;intro z _
  have he : 0 ≤ (if bad e (encode R m n z) then ‖v z‖^2 else 0) := by
    split;exact sq_nonneg _;exact le_rfl
  split
  · rename_i h
    by_cases hi : z.1 e = idle m
    · rw [reset,if_pos hi,sub_self,norm_zero,zero_pow (by decide)];exact he
    have hg : ¬good z.1 e := fun ht => h ⟨ht,hi⟩
    have hb : bad e (encode R m n z) := of_not_not fun hn => hg (not_bad e (z := encode R m n z) hn)
    rw [reset,if_neg hi,if_neg hg,sub_zero,if_pos hb]
  exact he

end JointAreaLaws.Clock
