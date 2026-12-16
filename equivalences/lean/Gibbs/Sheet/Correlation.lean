import Gibbs.Sheet.Field
import Gibbs.Static.PairMix

/-! # A pair of distant local projections in an exposed restriction -/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs.Sheet
open Peierls
variable {d n : ℕ}

def probe (d : ℕ) (i : Index n) : Op (Bits ({row d i}:Region d)) :=
  diagonal fun s => (up (s ⟨row d i,mem_singleton_self _⟩):ℂ)

lemma probe_bound (d : ℕ) (i : Index n) : ‖probe d i‖ ≤ 1 := by
  apply norm_diagonal_bound zero_le_one
  intro s
  unfold up
  split <;> simp

lemma probe_psd (d : ℕ) (i : Index n) : (probe d i).PosSemidef := by
  apply PosSemidef.diagonal
  intro s
  change (0:ℂ) ≤ (up (s ⟨row d i,mem_singleton_self _⟩):ℂ)
  rw [Complex.zero_le_real]
  unfold up
  split <;> simp

def measured (d : ℕ) (i : Index n) : Op (Bits (innerCube d n)) :=
  localOp (row_inside d i) (probe d i)

lemma measured_eq (d : ℕ) (i : Index n) :
    measured d i = diagonal fun s => (up (readout d n s (i,0)):ℂ) :=
  localOp_diagonal (row_inside d i) _

lemma mean_probe (hd : 3 ≤ d) (i : Index n) :
    (exposed d n).target.mean (measured d i) = ((1/2:ℝ):ℂ) := by
  rw [measured_eq]
  have p := target_mean (exposed_mat hd n) (fun σ => up (σ (i,0)))
  exact p.trans (congrArg Complex.ofReal ((flip_symmetry hd n).up_avg (i,0)))

lemma mean_joint (hd : 3 ≤ d) (i : Index n) :
    7/16 ≤ ((exposed d n).target.mean (measured d (0:Index n) * measured d i)).re := by
  rw [measured_eq,measured_eq,diagonal_mul_diagonal]
  have p := target_mean (exposed_mat hd n)
    (fun σ => up (σ (0,0)) * up (σ (i,0)))
  simp only [Complex.ofReal_mul] at p
  have h := congrArg Complex.re p
  rw [Complex.ofReal_re] at h
  exact ((flip_symmetry hd n).ordered i).trans h.ge

theorem correlation (hd : 3 ≤ d) (i : Index n) :
    3/16 ≤ ‖covariance (exposed d n).target (measured d (0:Index n)) (measured d i)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [covariance,mean_probe hd,mean_probe hd,Complex.sub_re,← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact (show (3/16:ℝ) = 7/16 - 1/2*(1/2) by norm_num).le.trans
    (sub_le_sub (mean_joint hd i) le_rfl)

theorem no_pair_mixing (hd : 3 ≤ d) : ¬PairMix (localize (family d)) := by
  intro p
  obtain ⟨r,w⟩ := p (1/8) (by norm_num)
  let n := r+1
  let j := Fin.last n
  have g := w (exposed d n) (exposed_mem _ _) (row d (0:Index n)) (row d j)
    (row_inside d _) (row_inside d _) (far hd (Nat.lt_succ_self r))
    (probe d _) (probe d _) (probe_bound _ _) (probe_bound _ _) (probe_psd _ _)
  exact (by norm_num : ¬(3/16:ℝ) ≤ 1/8) ((correlation hd j).trans g)

end Gibbs.Sheet
