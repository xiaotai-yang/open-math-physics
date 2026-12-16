import Gibbs.Triple.Expectation

/-! # Only the chosen neighborhood is needed to approximate the auxiliary expectation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}
variable {W₀ U₀ X₀ : Op (D.V Λ × G.V Λ)} {A₀ B₀ : Op (D.V Λ)}
  {η : State (G.V Λ)} {ω : State (D.V Λ)}

lemma reset_dist [Nonempty μ] (g : Op ι →⋆ₐ[ℂ] Op μ) (ρ : State ι) (A B : Op μ) :
    dist (reset g ρ A) (reset g ρ B) ≤ dist A B := by
  rw [dist_eq_norm,dist_eq_norm]
  have t := reset_norm g ρ (A-B)
  simpa only [reset,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib] using t

lemma view_dist [Nonempty μ] [Nonempty κ] (ξ : State (μ × κ)) (y : U ∈ unitary _) (X Y : Op (μ × κ)) :
    dist (view ξ U X) (view ξ U Y) ≤ dist X Y := by
  refine (reset_dist _ _ _ _).trans ?_
  rw [←pull_apply (map_unitary _ y),←pull_apply (map_unitary _ y),dist_eq_norm,
    ←map_sub,pull_norm,←map_sub,dist_eq_norm]
  exact embed_norm _ _

lemma near_test
    (l : Truncates (D.pair G) (Λ := Λ) W₀ U₀ ε)
    (e : 0 ≤ ε) (w : Vacuum (D.pair G)) (j : z ∈ Λ) :
    dist (Rotation.act W₀ (miss w Λ {z})) (Rotation.act U₀ (miss w Λ {z})) ≤ ε := by
  have m := miss_local w (singleton_subset_iff.mpr j)
  have t := (l (Parent.idOp _) (placed (Parent.idOp _) m) (Direct.one_site z)).1
  change dist (Rotation.act W₀ (miss w Λ {z})) (Rotation.act U₀ (miss w Λ {z})) ≤
    ε * (1+((0:ℕ):ℝ))^d * ‖miss w Λ {z}‖ at t
  rw [Nat.cast_zero,add_zero,one_pow,mul_one] at t
  exact t.trans (mul_le_of_le_one_right e (miss_proj w Λ {z}).bound)

end Gibbs.Triple
