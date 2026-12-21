import JointAreaLaws.Process.Circuit

/-! Expansion by subsets of faulty sites. The local error is raised to the number of faults, and the pressure is evaluated after their removal. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    {G : I → Energy X} {E : Finset I → Energy (I → X)}
    {A : Op (I → X)} {z : ℂ} {n : ℕ} {x η a : ℝ}

def price (a μ : ℝ) (S : Finset I) := if S = ∅ then μ else a^S.card

omit [Fintype I] in
theorem price_nonneg {μ : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ μ) (S : Finset I) :
    0 ≤ price a μ S := by unfold price;split <;> positivity

def volume (E : Energy X) (t : ℝ) := exp (log E.Z * t)

theorem Circuit.approximate (h : Circuit A G E z n x η) (F : Finset I)
    (V : I → Op (Fin n → X)) (ha : 0 ≤ a)
    (hv : ∀ i ∉ F, Bound history (V i - trajectory (Fin n) (G i) z) a) :
    sx (n*z.re) (branch A V F - heat (E F) (n*z)) ≤
      exp (n*η) * ∑ S ∈ Fᶜ.powerset,price a (n*η) S * volume (E (F ∪ S)) (n*z.re) := by
  let T (i : I) := trajectory (Fin n) (G i) z
  let U := F.piecewise (fun _ => 1) T
  have he : Fᶜ.piecewise V U = F.piecewise (fun _ => 1) V := by
    funext i;by_cases hi : i ∈ F <;> simp [hi,U]
  have hp : 0 < (n:ℝ)*z.re := mul_pos (by exact_mod_cast h.steps) h.time
  have hm := map_difference (connect A n) Fᶜ V U
  rw [he] at hm
  change sx _ (connect A n _ - _) ≤ _
  rw [← sub_add_sub_cancel _ (connect A n U) _,hm,← sum_erase_add _ _ (show ∅ ∈ Fᶜ.powerset by simp),
    mul_add,Finset.mul_sum]
  refine (sx_triangle hp h.small _ _).trans (add_le_add
    ((sx_sum hp h.small _ _).trans (sum_le_sum ?_)) ?_)
  · intro S hS
    obtain ⟨hs,hf⟩ := mem_erase.mp hS
    have ha' := h.errors F S ha (S.piecewise (V-U) U) (by
      intro i hi
      have hk := mem_compl.mp (mem_powerset.mp hf hi)
      simpa [hi,U,hk,T] using hv i hk) (by
      intro i hi;rw [piecewise_eq_of_notMem _ _ _ hi])
    apply ha'.trans_eq
    rw [price,if_neg hs,scale,volume,exp_add];ring
  · refine (h.exact_branch F).trans_eq ?_
    rw [price,if_pos rfl,union_empty,scale,volume,exp_add];ring


end JointAreaLaws.Process
