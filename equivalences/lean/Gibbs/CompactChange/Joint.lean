import Gibbs.CompactChange.Marginal

/-! # A joint estimate for a pair of replicas after a compact change -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
open Purity
variable {μ : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ]
  {f g : Op H.Space →⋆ₐ[ℂ] Op μ} {D : Energy μ}
variable {ω : State (Two H)} {t : T ⊆ H.sites}

lemma joint_prod (ρ : State (Block H)) (t : T ⊆ H.sites) :
    Within ((ρ.prod ρ).onAlgebra (tensorOp (sites t) (sites t)))
      ((ρ.onAlgebra (sites t)).prod (ρ.onAlgebra (sites t))) 0 := by
  apply tensor_states
  intro A B
  rw [State.onAlgebra_mean,tensor_test,State.prod_mean,State.prod_mean,
    State.onAlgebra_mean,State.onAlgebra_mean]

lemma Joint.iff :
    Joint H ω t δ ↔ Within (ω.onAlgebra (tensorOp (sites t) (sites t)))
      (((reference H).prod (reference H)).onAlgebra (tensorOp (sites t) (sites t))) δ :=
  ⟨fun k => carry (Within.refl _) (joint_prod _ _).symm k,
   fun k => carry (Within.refl _) (joint_prod _ _) k⟩

lemma Joint.subset (m : Joint H ω t δ) (a : A ⊆ T) : Joint H ω (a.trans t) δ := by
  rw [Joint.iff] at m ⊢
  have r : tensorOp (sites (a.trans t)) (sites (a.trans t)) =
      (tensorOp (sites t) (sites t)).comp (tensorOp (sites a) (sites a)) := by
    ext X : 1
    induction X using tensor_induction with
    | zero => simp
    | add A B u v => rw [map_add,map_add,u,v]
    | tensor A B => rw [StarAlgHom.comp_apply,tensor_test,tensor_test,tensor_test,
        ← sites_trans a t]; rfl
  rw [r]
  exact nested _ _ m

lemma Joint.relax (m : Joint H ω t δ) (z : δ ≤ ε) : Joint H ω t ε :=
  Within.relax m z

theorem outside_pair (h : Together f g) (l : Single H I D f) (r : Single H I D g)
    (w : change H I s δ) (p : product H (hood_sub : hood H.sites I (3*s) ⊆ H.sites) (6*s) ε) :
    Joint H (joined D h) (sdiff_subset : H.sites \ hood H.sites I (9*s) ⊆ H.sites)
      (4 * sqrt (δ+ε) + δ) := by
  have a := outside _ p
  have y := joint_certificate a (complement (sub_hood hood_sub)) (side_left h l w)
    (side_right h r w)
  exact y.subset (complement (double_hood (by omega)))

end CompactChange
end Gibbs
