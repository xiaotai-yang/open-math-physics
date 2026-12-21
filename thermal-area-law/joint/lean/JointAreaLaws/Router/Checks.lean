import JointAreaLaws.Router.Parts

/-! The row validity and occupancy prices are sums of single-digit and adjacent-digit observations. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} {m n l : ℕ}
abbrev Check (m : ℕ) := Pos m ⊕ Fin m ⊕ Unit

def firstPos : Check m → Pos m
  | .inl i => i
  | .inr (.inl j) => j.castSucc
  | .inr (.inr _) => 0

def secondPos : Check m → Pos m
  | .inl i => i
  | .inr (.inl j) => j.succ
  | .inr (.inr _) => 0

theorem check_card (m : ℕ) : (Fintype.card (Check m):ℝ) = 2*(m+1:ℝ) := by
  simp [Check,Pos];ring

def failed (v : Slot R m n) (x : Book R m n) : Check m → ℝ
  | .inl i => budget v.2 * (if singleOK v.2 i (x v i) then 0 else 1)
  | .inr (.inl j) => budget v.2 * (if (x v j.castSucc).1 = (x v j.succ).1 then 0 else 1)
  | .inr (.inr _) => if Device.outer v.2 then bit (flag (x v)) else 0

theorem failed_small (hn : 2^m ≤ n+1) (v : Slot R m n) (x : Book R m n) (i : Check m) :
    0 ≤ failed v x i ∧ failed v x i ≤ budget v.2 := by
  have hv := budget_one hn v.2
  rcases i with j|j|_
  · rw [failed];split <;> simp <;> linarith
  · rw [failed];split <;> simp <;> linarith
  rw [failed];split
  · exact ⟨bit_nn _,(bit_le _).trans hv⟩
  exact ⟨le_rfl,(budget_pos _).le⟩

variable [Fintype R] [DecidableEq R]

def rule (h : ℝ) (l : ℕ) (v : Slot R m n) (i : Check m) :=
  monitor l (fun x => 24*h*failed v x i)

theorem rule_bound {h : ℝ} (hh : 0 ≤ h) (hn : 2^m ≤ n+1) (l : ℕ) (v : Slot R m n)
    (i : Check m) : ‖rule h l v i‖ ≤ 24*h*budget v.2 := by
  apply monitor_norm
  intro x
  obtain ⟨ha,hb⟩ := failed_small hn v x i
  exact ⟨mul_nonneg (by positivity) ha,mul_le_mul_of_nonneg_left hb (by positivity)⟩

theorem rule_acts (P : Floor R m n l) (h : ℝ) (v : Slot R m n) (i : Check m) :
    Acts P.pack {P.cell (v,firstPos i),P.cell (v,secondPos i)} (rule h l v i) := by
  apply monitor_acts
  intro x y g
  have h₁ := g.data v (firstPos i) (mem_insert_self _ _)
  have h₂ := g.data v (secondPos i) (mem_insert_of_mem (mem_singleton_self _))
  rcases i with j|j|u
  · rw [firstPos] at h₁;rw [failed,failed,h₁]
  · rw [firstPos] at h₁;rw [secondPos] at h₂;rw [failed,failed,h₁,h₂]
  rw [firstPos] at h₁;rw [failed,failed,flag,flag,h₁]

theorem rule_all (h : ℝ) (l : ℕ) :
    ∑ v : Slot R m n,∑ i,rule h l v i =
    monitor l (fun x : Book R m n => 24*h*(faults x + copies x)) := by
  simp only [rule,monitor_sum]
  congr 1
  funext x
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,failed,← mul_sum,
    faults,copies,defects,← sum_add_distrib,mul_add,add_assoc]
  conv_rhs => rw [mul_sum]
  simp only [mul_add]


end JointAreaLaws.Router
