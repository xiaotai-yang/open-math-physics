import Gibbs.Readout.Time

/-! # Centering the time-evolved observable after truncation -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

lemma mapped (f : Op μ →⋆ₐ[ℂ] Op κ) (X : Op μ) (c : ℂ) :
    f (Response.shift X c) = Response.shift (f X) c := by rw [Response.shift,Response.shift,map_sub,map_smul,map_one]

lemma Ready.truncate (a : Ready F n r t ε) (h : ε ≤ 1) (v : 0 < ε)
    (m : H ∈ F) (i : I ⊆ H.sites) (o : I.Nonempty) (b : I.card ≤ n)
    (X : Op (Bits I)) (q : ‖X‖ ≤ 1) :
    ∃ P : Op (Bits (hood H.sites I r)), ‖P‖ ≤ 10 ∧
      ‖localOp hood_sub P - flow H.sampler t (H.energy.center (localOp i X))‖ ≤ ε ∧
      ∀ E : Exterior H.sites (hood H.sites I r), ‖E.value H.energy (localOp hood_sub P) -
        (E.value H.energy (localOp i X) - H.target.mean (localOp i X))‖ ≤ 2*ε := by
  obtain ⟨y,z⟩ := a.bounds H m I i o b
  obtain ⟨Y,p⟩ := z X
  let O := localOp i X
  let W := flow H.sampler t O
  let j : hood H.sites I r ⊆ H.sites := hood_sub
  let Z := localOp j Y
  have k : ‖W-Z‖ ≤ ε := p.trans (mul_le_of_le_one_right v.le q)
  have u : ‖O‖ ≤ 1 := (localOp_norm i X).trans q
  have b' : ‖W‖ ≤ 2 := (CKG.flow_bound H.energy (onsite H.sites) a.time O).trans
    (mul_le_of_le_one_right zero_le_two u)
  let c := H.target.mean O
  refine ⟨Response.shift Y c,?_,?_,?_⟩
  · apply (Interior.isometry (localOp j) _).trans
    rw [mapped,Response.shift]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_one,mul_one]
    have q₁ : ‖Z‖ ≤ ε + 2 := (norm_le_norm_sub_add Z W).trans
      (add_le_add ((norm_sub_rev _ _).le.trans k) b')
    have q₂ : ‖c‖ ≤ 1 := (H.target.mean_bound _).trans u
    exact (add_le_add q₁ q₂).trans (by linarith only [h])
  · rw [mapped,Response.shift,Energy.center,map_sub,map_smul,flow_unital _ H.unital]
    change ‖Z-c • (1 : Op H.Space) - (W-c • 1)‖ ≤ ε
    rw [sub_sub_sub_cancel_right,norm_sub_rev]
    exact k
  intro E
  have j₁ : ‖(changed H E).mean W - (changed H E).mean O‖ ≤ ε := by
    have l := (y E X).trans (mul_le_of_le_one_right v.le q)
    rw [localOp_id] at l
    rw [changed_mean,changed_mean]
    exact l
  rw [← changed_mean,← changed_mean,mapped,mean_shift]
  change ‖(changed H E).mean Z - c - ((changed H E).mean O - c)‖ ≤ 2*ε
  rw [sub_sub_sub_cancel_right,two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((changed H E).mean W) _).trans
  exact add_le_add (by rw [← State.mean_diff] 
                       exact ((changed H E).mean_bound _).trans ((norm_sub_rev _ _).le.trans k)) j₁

end Gibbs.Readout
