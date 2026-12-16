import Gibbs.Sheet.Readout
import Gibbs.Sheet.Diagonal

/-!
# A cancellation destroyed by open restriction

The interaction consists of a disagreement penalty on each bond and its
negative on a larger assigned support. The larger term acts as identity
on a spectator above the plane. The assembled table is a genuine
finite-range, uniformly bounded interaction under the specified-support
convention in Gibbs.Tables.Model.
-/
noncomputable section
namespace Gibbs.Sheet
open Matrix Finset Real Peierls
open scoped Matrix.Norms.L2Operator
variable {d n : ℕ}

def penalty (d : ℕ) (e : Bond n) (s : Bits (edge d e)) : ℝ :=
  if s ⟨face d e.2,edge_first d e⟩ = s ⟨face d (dest e),edge_second d e⟩ then 0 else cost

def direct (d : ℕ) (e : Bond n) : Op (Bits (edge d e)) :=
  diagonal fun s => (penalty d e s:ℂ)

def cancel (d : ℕ) (e : Bond n) : Op (Bits (pad d e)) :=
  -localOp (pad_includes d e) (direct d e)

def table (d n : ℕ) : Interaction d :=
  Assembly.make (edge (n := n) d) (direct d) + Assembly.make (pad (n := n) d) (cancel d)

lemma direct_herm (d : ℕ) (e : Bond n) : (direct d e).IsHermitian :=
  real_diagonal _

lemma direct_bound (d : ℕ) (e : Bond n) : ‖direct d e‖ ≤ cost := by
  refine norm_diagonal_bound cost_pos.le ?_
  intro s
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold penalty
  split
  · simpa using cost_pos.le
  · rw [abs_of_pos cost_pos]

lemma cancel_herm (d : ℕ) (e : Bond n) : (cancel d e).IsHermitian :=
  (embed_hermitian _ (direct_herm d e)).neg

lemma cancel_bound (d : ℕ) (e : Bond n) : ‖cancel d e‖ ≤ cost := by
  rw [cancel,norm_neg]
  exact (localOp_norm _ _).trans (direct_bound d e)

lemma table_herm (Λ : Region d) (n : ℕ) : HermitianOn Λ (table d n) :=
  (Assembly.hermitian _ _ (direct_herm _) _).add (Assembly.hermitian _ _ (cancel_herm _) _)

lemma table_range (Λ : Region d) (n : ℕ) : RangeOn Λ (table d n) 2 :=
  (Assembly.finite_range _ _ (edge_small _) _).add (Assembly.finite_range _ _ (pad_small _) _)

def budget (d : ℕ) : ℝ := ((2*3^d:ℕ):ℝ)*cost + ((2*3^d:ℕ):ℝ)*cost

lemma budget_nonneg (d : ℕ) : 0 ≤ budget d := by
  have := cost_pos
  unfold budget;positivity

lemma table_incident (hd : 3 ≤ d) (Λ : Region d) (n : ℕ) :
    Incident Λ (table d n) (budget d) :=
  (Assembly.incident _ _ cost_pos.le (direct_bound _) (edge_count hd) Λ).add
    (Assembly.incident _ _ cost_pos.le (cancel_bound _) (pad_count hd) Λ)

lemma edge_nonempty (d : ℕ) (e : Bond n) : (edge d e).Nonempty := ⟨_,edge_first d e⟩

theorem full_total (d n : ℕ) : total (outerCube d n) (table d n) = 0 := by
  rw [table,total_add,
    Assembly.retain _ _ (fun e => (edge_inside d e).trans (inside d n)) (edge_nonempty d),
    Assembly.retain _ _ (pad_inside d) (fun e => (edge_nonempty d e).mono (pad_includes d e)),
    ← sum_add_distrib]
  refine sum_eq_zero fun e _ => ?_
  rw [cancel,map_neg,localOp_trans,add_neg_cancel]

lemma penalty_on (e : Bond n) (s : Bits (innerCube d n)) :
    (penalty d e (selectBits (edge_inside d e) s):ℂ) =
      if e ∈ walls (readout d n s) then (cost:ℂ) else 0 := by
  simp only [wall_iff]
  unfold penalty
  change Complex.ofReal (if readout d n s e.2 = readout d n s (dest e) then 0 else cost) = _
  split <;> simp_all

theorem cut_total (hd : 3 ≤ d) (n : ℕ) :
    total (innerCube d n) (table d n) = plane (readout d n) := by
  rw [table,total_add,Assembly.discard _ _ (pad_outside hd),
    add_zero,Assembly.retain _ _ (edge_inside d) (edge_nonempty d)]
  simp only [direct,localOp_diagonal]
  rw [sum_diagonal,plane]
  congr 1
  funext s
  simp only [penalty_on]
  rw [← sum_filter,show (univ.filter fun e => e ∈ walls (readout d n s)) =
    walls (readout d n s) by ext; simp,sum_const,nsmul_eq_mul,energy,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_comm]

end Gibbs.Sheet
