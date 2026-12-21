import JointAreaLaws.Cells.Physical

/-! Charge every wire at its two end cells. Counting in reverse
order gives an estimate independent of how the lengths compare. -/
noncomputable section
namespace JointAreaLaws.Cells.Paths
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
  {D d k : ℕ} {Λ : Box D d} {n : I → ℕ} (P : Paths Λ n k)
set_option maxHeartbeats 750000

def head (i : I) := P.place i 0
def tail (i : I) := P.place i (Fin.last _)
def edge (i : I) : Λ.Region := {P.head i,P.tail i}
def touches (i : I) := univ.filter fun j => ¬Disjoint (P.edge i) (P.edge j)

omit [DecidableEq I] in
theorem edge_load (i : I) (z : Λ.Point) :
    debit (P.edge i) 1 z ≤ P.load i z := by
  rw [debit]
  split
  · rename_i h
    rcases mem_insert.mp h with h|h
    · rw [h];simpa [atSite,head] using P.load_one i 0 (P.head i)
    rw [mem_singleton.mp h];simpa [atSite,tail] using P.load_one i (Fin.last _) (P.tail i)
  exact sum_nonneg fun _ _ => by unfold atSite;split <;> simp

omit [DecidableEq I] in
theorem touches_count (j : I) : ((P.touches j).card:ℝ) ≤ 2*k := by
  have h (i : I) : (if ¬Disjoint (P.edge j) (P.edge i) then (1:ℝ) else 0) ≤
      P.load i (P.head j) + P.load i (P.tail j) := by
    refine le_trans ?_ (add_le_add (P.edge_load _ _) (P.edge_load _ _))
    simp only [edge,debit,disjoint_insert_left,disjoint_singleton_left]
    split_ifs <;> norm_num;tauto
  have h' := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at h'
  unfold touches
  linarith [P.load_total (P.head j),P.load_total (P.tail j)]

omit [DecidableEq I] in
theorem touches_swap (i j : I) : j ∈ P.touches i ↔ i ∈ P.touches j := by
  simp only [touches,mem_filter,mem_univ,true_and,disjoint_comm]

theorem touches_total (f : I → ℝ) (hf : ∀ i,0 ≤ f i) :
    (∑ i,∑ j ∈ P.touches i,f j) ≤ 2*k * ∑ j,f j := by
  have he : (∑ i,∑ j ∈ P.touches i,f j) = ∑ i,∑ j,if j ∈ P.touches i then f j else 0 := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he,sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have hq : (univ.filter fun i => j ∈ P.touches i) = P.touches j := by
    ext i;simp only [mem_filter,mem_univ,true_and];exact P.touches_swap _ _
  rw [← sum_filter,hq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (P.touches_count _) (hf _)

variable (e : X ≃ Λ.Config) (L : Network I X) (Q : Paths Λ L.n k) {t : ℝ}

def expense (t : ℝ) (f : Λ.Point → ℝ) (i : I) :=
  (f (Q.head i) + f (Q.tail i)) + ∑ j ∈ Q.touches i,L.amplitude t j

theorem exposure (ht : 0 ≤ t) {f : Λ.Point → ℝ} (h : aligned e L Q)
    (hb : Supply e L.base f) (s : Finset I) (i : I) :
    (L.ends s i).Near (L.remainder t s i) (expense L Q t f i) := by
  refine L.nearby ht s i (Q.touches i) (hb.near (h i)) (fun j hj => ?_) le_rfl
  exact (h i).remote (h j) (of_not_not (fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩)))

omit [Nonempty X] in
theorem total_expense (ht : 0 ≤ t) (f : Λ.Point → ℝ) :
    ∑ i,expense L Q t f i ≤
      (∑ i,(f (Q.head i)+f (Q.tail i))) + 2*k * ∑ i,L.amplitude t i := by
  unfold expense;rw [sum_add_distrib]
  exact add_le_add le_rfl (Q.touches_total _ (L.amplitude_nn ht))

end JointAreaLaws.Cells.Paths
