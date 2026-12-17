import Magnets.Targets
import Magnets.Columns.Slice
import Magnets.Width.Mixing

/-! # Volume growth and the geometric hypotheses for the two dilution laws -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

theorem volume_tendsto (h : 0 < d) : Tendsto (volume d) atTop atTop :=
  (tendsto_pow_atTop h.ne').comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)

theorem log_volume_tendsto (h : 0 < d) : Tendsto (fun n => log (volume d n)) atTop atTop :=
  tendsto_log_atTop.comp (volume_tendsto h)

lemma volume_mono (d n : ℕ) : volume d n ≤ volume (d+1) n :=
  pow_le_pow_right₀ (by simp) (Nat.le_succ d)

lemma volume_vanish (h : 0 < d) (a : 0 < A) :
    Tendsto (fun n => volume d n ^ (-A)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop a).comp (volume_tendsto h)

def SmallPieces (l : Law) (Λ : Region d) (E : Finset (Edge d)) (m : ℝ) :=
  match l with
  | .iid => Sparse Λ E m
  | .column => Thin Λ E m

theorem pieces (u : 2 ≤ d) (h : 0 ≤ p) (t : p < pc (directions l d)) (a : 0 < A) :
    ∃ m : ℝ, 0 < m ∧ ∀ n, 1 ≤ log (volume d n) →
      chance p (keys (box d n) l) (fun F =>
        ¬SmallPieces l (box d n) (retained (box d n) l F) (m * log (volume d n))) ≤
          (volume d n)^(-A) := by
  have b : p ∈ Set.Icc (0:ℝ) 1 := ⟨h,t.le.trans (pc_le_one _)⟩
  obtain ⟨m,v,w⟩ := (finite_criterion h t).logarithmic b a
  refine ⟨m,v,?_⟩
  intro n j
  cases l with
  | iid =>
    rw [keys_iid]
    exact le_trans (chance_mono b (fun F t g => by rwa [SmallPieces,retained_iid t] at g))
      (w (Subset.refl _) (box_volume d n).le j)
  | column =>
    cases d with
    | zero => omega
    | succ d =>
      exact (Columns.failure b d n _).trans
        (w (Subset.refl _) ((box_volume d n).trans_le (volume_mono d n)) j)

lemma two_surface (v : ℝ) : surface 2 v = √v := by
  rw [surface,sqrt_eq_rpow]
  norm_num

end Magnets
