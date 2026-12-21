import ThermalSeparability.Powers.Register
import ThermalSeparability.Powers.Distribute

/-! Strong subadditivity for one prefix, with the added register first. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A] [Nonempty B] [Nonempty C]

namespace Site
variable (P : Site B)

omit [Nonempty B] in
theorem add_red (ρ : State (A × B)) :
    (right ((add A P).red ρ)).mat = (P.red (right ρ)).mat := by
  rw [P.red_mat,right_mat ρ]
  erw [right_mat,(P.add A).red_mat]
  ext i j : 1
  change (∑ x : A, ∑ y : P.R, ρ.mat (x,P.split (i,y)) (x,P.split (j,y))) =
    ∑ y : P.R, ∑ x : A, ρ.mat (x,P.split (i,y)) (x,P.split (j,y))
  exact sum_comm

omit [Nonempty B] in
theorem expand_ssa (ρ : State (A × B)) :
    S ρ + S (P.red (right ρ)) ≤ S ((add A P).red ρ) + S (right ρ) := by
  let χ := ρ.relabel (add A P).split
  have e : (right (ungroup χ)).mat = ((right ρ).relabel P.split).mat := by
    rw [right_mat,ungroup,State.relabel_mat,State.relabel_mat,right_mat]
    ext i j : 1
    unfold χ
    erw [State.relabel_mat]
    rfl
  have he := conditional_all χ
  erw [conditional,S_congr e,S_relabel,S_congr (show (right (left χ)).mat = (P.red (right ρ)).mat from P.add_red ρ)] at he
  change 0 ≤ S ((add A P).red ρ) + S (right ρ) - S (P.red (right ρ)) - S χ at he
  rw [show S χ = S ρ from S_relabel _ _] at he
  linarith!

omit [Nonempty B] in
theorem entropy {σ : State B} (hp : σ.Faithful) :
    entropyCondition (sndOp A B (σ.eval log)) (P.expand A) := by
  intro ρ _
  have e := (right ρ).entropy_nonneg σ hp
  rw [State.entropy,State.mean_diff,Complex.sub_re,State.log_self] at e
  have er : S (right ρ) + ((right ρ).mean (σ.eval log)).re ≤ 0 := by
    unfold S
    linarith
  change S ((skip A P).red ρ) - S ((add A P).red ρ) + _ ≤ _
  rw [S_congr (P.skip_red ρ),mean_snd]
  linarith! only [P.expand_ssa ρ,er]

omit [Nonempty B] in
theorem expand_grows {P Q : Site B} (h : P.Before Q) : grows (P.expand A) (Q.expand A) :=
  ⟨h.skip,h.add⟩

omit [Nonempty B] in
theorem outside_second {Y : Op B} (h : P.Outside Y) :
    (P.expand A).big.Outside (sndOp A B Y) := h.add

end Site
end ThermalSeparability.Powers
