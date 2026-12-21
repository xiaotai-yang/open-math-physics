import JointAreaLaws.Decode.Buffer
import JointAreaLaws.Decode.ConditionalHeat

/-! Free energy and information for a device with a classical readout.
The two bounds use the same output state. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs CkgGap Real Equiv Finset Plane Lower
open scoped Matrix.Norms.L2Operator Kronecker

variable {X Y Z F Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype F] [DecidableEq F] [Fintype Q] [DecidableEq Q]

def physical (X Y Z F : Type) : ((X × Y × F) × Z) ≃ (X × Y × Z) × F :=
  (between X Y Z F).trans (moveOut X Y Z F).symm

theorem entropy_nn (ρ : State X) : 0 ≤ S ρ := by
  rw [S,State.negEntropy,le_neg_iff_add_nonpos_left,add_zero]
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ρ.pos _)
    (log_nonpos (ρ.pos _) (ρ.prob_le_one _))

theorem entropy_upper [Nonempty X] (ρ : State X) (E : Energy X) :
    S ρ ≤ (ρ.mean E.mat).re + log E.Z := by
  have h := ρ.entropy_nonneg E.gibbs E.faithful
  rw [E.entropy_formula] at h
  rw [S];linarith

theorem gibbs_free [Nonempty X] (E : Energy X) : (E.gibbs.mean E.mat).re - S E.gibbs = -log E.Z := by
  have h := E.entropy_formula E.gibbs
  rw [State.entropy_self] at h
  rw [S];linarith

theorem free_trial [Nonempty X] (E : Energy X) (ρ : State X) :
    -log E.Z ≤ (ρ.mean E.mat).re - S ρ := by linarith [entropy_upper ρ E]

variable (f : X → Q)

theorem information_read [Nonempty X] [Nonempty Q] [Nonempty Y] [Nonempty Z] [Nonempty F]
    (ρ : State ((X × Y × Z) × F)) :
    conditional ((read f (left ρ)).relabel (Equiv.prodAssoc Q Y Z)) - 2*S (right ρ) ≤
      conditional (ρ.relabel (physical X Y Z F)) := by
  let τ := ρ.relabel (moveOut X Y Z F).symm
  have hj : (orient (left τ)).mat = (left ρ).mat := by
    have he := unbuffered_left τ
    rw [unbuffered,show τ = ρ.relabel (moveOut X Y Z F).symm from rfl,
      show (ρ.relabel (moveOut X Y Z F).symm).relabel (moveOut X Y Z F) = ρ from
        ρ.relabel_cancel (moveOut X Y Z F).symm] at he
    exact he.symm
  have he : (right τ).mat = (right ρ).mat := by
    rw [right_mat,right_mat]
    ext i j
    simp only [matPtrace1,τ,State.relabel_mat,submatrix_apply]
    exact Equiv.sum_comp (Equiv.prodAssoc X Y Z) (fun a => ρ.mat (a,i) (a,j))
  have hu : read f (orient (left τ)) = read f (left ρ) := by
    have hcopy : copy f (orient (left τ)) = copy f (left ρ) := by
      unfold copy push
      congr 1
      rw [hj]
    rw [read,read,hcopy]
  have hm := measure_le f (left τ)
  rw [outcome,hu] at hm
  have ht := buffer_cost τ
  rw [S_congr he] at ht
  exact (sub_le_sub hm le_rfl).trans ht

theorem entropy_read [Nonempty X] [Nonempty Y] [Nonempty F] (hf : Function.Surjective f)
    {K : Op X} {p : X → ℝ} {α : ℝ} (h : conditionalHeat f K p α)
    (ρ : State ((X × Y) × F)) (hp : ρ.Faithful) :
    S ρ ≤ S (read f (left ρ)) + α + ((left (left ρ)).mean
      (K+diagonal (fun x => (p x:ℂ)))).re + S (right ρ) :=
  (subadditivity ρ).trans (add_le_add_left (read_entropy hf h _ (faithful_left hp)) _)

variable [Nonempty X] [Nonempty Y] [Nonempty F] [Nonempty Q]

theorem certification (hf : Function.Surjective f)
    {K : Op X} {p : X → ℝ} {α : ℝ} (h : conditionalHeat f K p α)
    (E : Energy ((X × Y) × F)) (R : Energy (Q × Y)) (P : Energy F)
    {η u : ℝ} (trial : -log E.Z ≤ -log R.Z + u)
    (comparison :
      ((read f (left E.gibbs)).mean R.mat).re +
        ((left (left E.gibbs)).mean (K+diagonal (fun x => (p x:ℂ)))).re +
        2*((right E.gibbs).mean P.mat).re ≤ (E.gibbs.mean E.mat).re + η) :
    (read f (left E.gibbs)).entropy R.gibbs + S (right E.gibbs) ≤ α+η+u+2*log P.Z := by
  have h₁ := entropy_read f hf h _ E.faithful
  have h₂ := entropy_upper (right E.gibbs) P
  rw [R.entropy_formula]
  have hg := gibbs_free E
  unfold S at *
  linarith

end JointAreaLaws.Decode
