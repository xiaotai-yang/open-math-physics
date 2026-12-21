import JointAreaLaws.Tree.Propagation

/-! The total cost of auxiliary occupations and blocked transfers in
the trial state. -/
noncomputable section
namespace JointAreaLaws.Tree
open Finset Real Core Matrix Gibbs
set_option synthInstance.maxSize 512
variable {R C E : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {m n : ℕ}
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (u : (Address R m → Bool) → E)

def spill (v : Data R C m n → E) := ∑ x, extra D x * ‖v x‖^2

def blockage (v : Data R C m n → E) :=
  ∑ e : Joint R m n,capacityEdge e.2*jam D v e

def outsideCount (R : Type) [Fintype R] (m : ℕ) := (Fintype.card R:ℝ)*2^(m+1)

def branchSum (R : Type) [Fintype R] (m n : ℕ) :=
  (Fintype.card R:ℝ)*(2*m*amount n)

theorem spill_bound {s : ℝ} (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s)
    (hn : 2^m < n+1) :
    spill D (propagate D u n) ≤ outsideCount R m*s*mass (propagate D u n) := by
  let F (r : R) (x : Data R C m n) :=
    away D x r * ‖propagate D u n x‖^2
  let T := s*mass (propagate D u n)
  have he (r) : ∑ x, F r x ≤ (1+(Fintype.card (Node m):ℝ))*T := by
    simp only [F,away,add_mul,sum_mul,sum_add_distrib,one_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun (x : Data R C m n) (a : Node m) =>
      (if x (r,external a) = D.blank then (0:ℝ) else 1) * ‖propagate D u n x‖^2)]
    apply add_le_add (rare_single D u hs hr hn _)
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_le_sum fun _ _ => rare_single D u hs hr hn _
  simp only [spill,extra,sum_mul]
  rw [sum_comm]
  apply (sum_le_sum fun r _ => he r).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h : 1+(Fintype.card (Node m):ℝ) = 2^(m+1) := by
    rw [add_comm];exact_mod_cast count_nodes m
  rw [h,outsideCount]
  unfold T;ring

def jamWeight (e : Edge m n) := if splitEdge e then capacityEdge e else 0

theorem jam_total (R : Type) [Fintype R] (m n : ℕ) :
    ∑ e : Joint R m n,jamWeight e.2 = branchSum R m n := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,branchSum]
  congr 1
  rw [sum_edges]
  simp only [jamWeight,aisle,last,entry,link,splitEdge,capacityEdge,Bool.false_eq_true,
    if_false,if_true,sum_const_zero,zero_add]
  exact branch_quota _ _

theorem mark_nn (e : Edge m n) : 0 ≤ jamWeight e := by
  unfold jamWeight;split;exact (capacity_pos _).le;exact le_rfl

omit [NormedSpace ℝ E] in
theorem jam_weight (v : Data R C m n → E) (e : Joint R m n) :
    capacityEdge e.2 * jam D v e = jamWeight e.2 * jam D v e := by
  unfold jamWeight
  split
  · rfl
  rename_i h
  have hz : jam D v e = 0 := sum_eq_zero fun _ _ => if_neg (fun he => h he.1)
  rw [hz,mul_zero,mul_zero]

theorem blockage_bound {s : ℝ} (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s)
    (hn : 2^m < n+1) :
    blockage D (propagate D u n) ≤ branchSum R m n*s^2*mass (propagate D u n) := by
  rw [← jam_total,mul_assoc,Finset.sum_mul]
  exact sum_le_sum fun e _ => (jam_weight _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (rare_double D u hs hr hn e) (mark_nn _))

def movement (v : Data R C m n → E) := ∑ e : Joint R m n,capacityEdge e.2*toll D v e

theorem expense_split (b : ℝ) (v : Data R C m n → E) :
    expense D v b = b*movement D v + 2*blockage D v := by
  simp only [expense,energy,blockage,movement,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem trial_static (n : ℕ) : movement D (propagate D u n) = 0 := by
  simp only [movement,propagate_toll,mul_zero,sum_const_zero]

theorem trial_signal {b : ℝ} (O : Address R m → Test E) (hb : 0 < b)
    {s : ℝ} (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s) (hn : 2^m < n+1) :
    |(∑ q,idealValue O q (u q)) - ∑ x,tip D O x (propagate D u n x)| ≤
      (2*branchSum R m n*s^2 + dilution R m n b + outsideCount R m*s)*mass (propagate D u n) := by
  have h := trial_route D O (propagate D u n) hb (fun _ => propagate_sound D u)
  have ht (x : Data R C m n) :
      idealValue O (content D x) (propagate D u n x) =
      density D x * idealValue O (content D x) (u (content D x)) := by
    simp only [idealValue,propagate,Test.scale,sq_sqrt (density_nn _ _),mul_sum,mul_ite,mul_zero]
  simp_rw [ht] at h
  rw [propagate_sum D hn.le (fun q => idealValue O q (u q)),expense_split,trial_static] at h
  have h₁ := spill_bound D u hs hr hn
  unfold spill at h₁
  linarith [blockage_bound D u hs hr hn]

end JointAreaLaws.Tree
