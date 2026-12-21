import ThermalSeparability.Signals.Orders

/-! Remove two local unitaries from the labels. One is discarded on
the output, the other is transferred to the mirror. Only the global
right column needs to be stationary in this estimate. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

variable {V : Op X} {t : ℝ}

omit [DecidableEq I] [DecidableEq J] in
theorem inner_shift (ρ : State X) (h : Iso L) (V U : Op X) (R R' : J → Op X) :
    size ρ (lr L (post V R) - lr L (post U R')) =
      size ρ (post V R - post U R') := by
  rw [←iso_change h ρ (post V R-post U R')]
  congr 1
  funext i;rw [Pi.sub_apply,lr,lr,lr,Pi.sub_apply,Matrix.mul_sub]

omit [DecidableEq J] in
theorem inserted (ρ : State X) (h : Stationary ρ R) (k : V ∈ unitaryGroup _ ℂ) (U : Op X)
    (R' : J → Op X) :
    size ρ (post U R-post V R') ≤ matHsNorm ((U-V)*ρ.eval sqrt) + size ρ (R-R') := by
  apply (triangle _ _ (post V R) _).trans_eq
  rw [show post U R-post V R = post (U-V) R by
    funext i;rw [Pi.sub_apply,post,post,post,Matrix.sub_mul],under_stationary h,
    show post V R-post V R' = post V (R-R') by
      funext i;rw [Pi.sub_apply,post,post,post,Pi.sub_apply,Matrix.mul_sub],post_size k]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem signal_forward (hp : ρ.Faithful) (L : I → Op X) (R : J → Op X) (t : ℝ) :
    record ρ (lr L (forward ρ t R)) = record ρ (lr L (post (cp ρ (axis t)) R)) := by
  have e : lr L (forward ρ t R) =
      pre (lr L (post (cp ρ (axis t)) R)) (cp ρ (axis t))ᴴ := by
    funext i
    simp only [lr,forward,rotate,post,pre,Matrix.mul_assoc]
  rw [e,record_before]
  rw [conjTranspose_conjTranspose]
  exact phase_fix hp _

theorem short_record (hp : ρ.Faithful) (hl : Iso L) (hr : Iso R) (hr' : Iso R')
    (hs : Stationary ρ R) (U V : Op X) (hu : U ∈ unitaryGroup _ ℂ) (hv : V ∈ unitaryGroup _ ℂ)
    (lc : ∀ i, Commute (L i) V) (rc : ∀ j, Commute U (R' j)) (t : ℝ) :
    trNorm (record ρ (lr L (forward ρ t R)) - record ρ (lr L R')) ≤
      2*(matHsNorm ((cp ρ (axis t)-V*U)*ρ.eval sqrt) + size ρ (R-R')) +
      2*matHsNorm (U*ρ.eval sqrt-ρ.eval sqrt*U) := by
  have b : V*U ∈ unitaryGroup _ ℂ := (unitaryGroup _ ℂ).mul_mem hv hu
  have g : lr L (post (V*U) R') = post V (pre (lr L R') U) := by
    funext i
    simp only [lr,post,pre,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (L i.1), (lc _).eq,Matrix.mul_assoc,(rc _).eq]
  rw [signal_forward hp]
  have hf : cp ρ (axis t) ∈ unitaryGroup _ ℂ := cp_unitary ρ hp t
  have a := record_change ρ (hl.lr (hr.post hf)) (hl.lr (hr'.post b))
  rw [inner_shift ρ hl] at a
  apply (tr_triangle _ _ _).trans
  apply add_le_add (a.trans (mul_le_mul_of_nonneg_left (inserted ρ hs b _ _) (by norm_num)))
  rw [g,record_after _ _ hv]
  exact record_shift ρ (hl.lr hr') hu

end ThermalSeparability.Columns
