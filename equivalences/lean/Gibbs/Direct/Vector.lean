import Gibbs.Direct.Telescope

/-! # Every pure state on the two copies comes from a normalized matrix -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {Y : Op μ} {ω : State (μ × μ)} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {j : Op ι →⋆ₐ[ℂ] Op κ} {t : Op κ →⋆ₐ[ℂ] Op μ}

lemma render_vector (p : Renders (Alignment.vec Y) ω) :
    VectorState (Parent.idOp μ) (Parent.idOp μ) Y ω := by
  intro L
  induction L using tensor_induction with
  | zero => simp [Recovery.act]
  | add X B h k =>
    have q : ∀ M N : Op (μ × μ),
        Recovery.act (Parent.idOp μ) (Parent.idOp μ) (M+N) Y =
          Recovery.act (Parent.idOp μ) (Parent.idOp μ) M Y +
          Recovery.act (Parent.idOp μ) (Parent.idOp μ) N Y := by
      intros
      simp only [Recovery.act,map_add,Matrix.add_mul,sum_add_distrib]
    rw [q,Matrix.mul_add,trace_add,State.mean_add,h,k]
  | tensor A B =>
    rw [p.mean,vec_action,vec_inner,act_tensor]
    rfl

lemma pure_amplitude (h : Alignment.Pure ω) :
    ∃ Y : Op μ, trace (Yᴴ*Y) = 1 ∧ VectorState (Parent.idOp μ) (Parent.idOp μ) Y ω := by
  obtain ⟨x,p⟩ := h
  let Y : Op μ := Matrix.of fun i j => x (i,j) ()
  have e : Alignment.vec Y = x := by ext ⟨i,j⟩ u; cases u; rfl
  have v : Renders (Alignment.vec Y) ω := e.symm ▸ p
  exact ⟨Y,by rw [←vec_inner];exact v.unit,render_vector v⟩

lemma tensor_test_state (v : VectorState (Parent.idOp μ) (Parent.idOp μ) Y ω)
    (X B : Op μ) : ω.mean (X ⊗ₖ B) = trace (Yᴴ*(X*Y*Bᵀ)) := by
  rw [←v,act_tensor]
  rfl

lemma local_vector [Nonempty κ] (l : RealForm j) (a : RealForm g)
    (v : VectorState (Parent.idOp μ) (Parent.idOp μ) Y ω)
    (p : trace (Yᴴ*Y) = 1) (s : t.comp j = g) :
    Within (ω.onAlgebra (both g)) ((Copy.part Y p t).onAlgebra (tensorOp g j)) 0 := by
  apply tensor_states
  intro X B
  rw [State.onAlgebra_mean,State.onAlgebra_mean,both,tensor_test,tensor_test,
    tensor_test_state v,←Copy.part_vector p t,act_tensor,←l,←a]
  change trace (Yᴴ*(g X*Y*g Bᵀ)) = trace (Yᴴ*(g X*Y*(t.comp j) Bᵀ))
  rw [s]

end Direct
end Gibbs
