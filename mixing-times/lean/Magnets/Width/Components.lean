import Magnets.Spin.Sealed
import Magnets.Width.Gap

/-! # Deterministic mixing theorem for noncommuting diluted spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}

open Islands

def Blocks (Λ : Region d) (E : Finset (Edge d)) (m b : ℝ) :=
  ∀ z ∈ Λ, ∃ I ⊆ Λ, z ∈ I ∧ Sealed E I ∧ (I.card:ℝ) ≤ m ∧ Width I (inside E I) b

def runTime (C q m b N : ℝ) :=
  budget q m N * exp (C*(1+log (2+m)+b))

theorem component_time (d R : ℕ) (p : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Region d} (q : IsCube Λ) {E : Finset (Edge d)}
      {w : Coupling d} {h m b : ℝ}, Short R E → LocalWeights E w h J →
      0 ≤ m → 0 ≤ b → Blocks Λ E m b →
      Upper (magnet q E w h) (runTime C (load d R J) m b Λ.card) := by
  obtain ⟨C,a,r⟩ := width_gap d R p
  refine ⟨C,a,?_⟩
  intro Λ q E w h m b l k u v f
  let g := exp (-C*(1+log (2+m)+b))
  have y : Covered (magnet q E w h) (load d R J) m g := by
    intro z i
    obtain ⟨I,o,t,s,e,j⟩ := f z i
    refine ⟨I,o,t,s.separate q w h o,e,?_,?_⟩
    · rw [Sample.piece_mat]
      exact ((load_ok Λ l p k).2.restrict o).norm_total
    have w₀ : LocalWeights (inside E I) w h J := ⟨fun x hx => k.1 _ (inside_sub hx),k.2⟩
    have c := r inside_ok (fun x hx => l _ (inside_sub hx)) w₀ (piece_energy q E w h o) v j
    have y : g ≤ widthRate C I.card b := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (add_le_add (add_le_add le_rfl
        (log_le_log (by positivity) (add_le_add le_rfl e))) le_rfl) (by linarith)
    exact fun A z n a h => y.trans (c A z n a h)
  have c := y.upper (load_nonneg _ _ p) u (exp_pos _)
  rw [runTime,← div_inv_eq_mul,← exp_neg,← neg_mul]
  exact c

end Magnets
