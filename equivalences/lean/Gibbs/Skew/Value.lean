import Gibbs.Skew.Read

/-! # One local profile also bounds every joint failure -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Rotation Detector
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {ρ : State ξ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {V : Reduction.Joint H G}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

lemma joint_value (h : unitVec (vec Y)) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (a₀ : Tiny (plus G) x q a V) (e : V*((reference H).mat ⊗ₖ τ.mat) = 0) :
    matHsNorm (frame H G f g V*(vec Y ⊗ₖ τ.mat)) ≤
      a * S.profile t₀ h f g x := by
  let ρ := LocalError.restrict (tensorOp f g) h
  let L := back U V
  have b : Tiny (plus G) x q (a*S.u) L :=
    S.good (Direction.pulls t₀.unit t₀.quasi t₀.coeff) a₀
  have z : L * Reduction.vacuum H w₀ = 0 :=
    pull (Z := Reduction.vacuum H w₀) t₀.unit (by rw [show act U (Reduction.vacuum H w₀) = _ from t₀.out];exact e)
  have y := Smear.first_bound (v:=w₀) b z (LocalError.prepared f g h t₀)
  have k := (sq_eq_sq₀ (nn (LocalError.prepared f g h t₀) L) (nn (ρ.prod τ) V)).mp
    (Smear.equivalent t₀.unit ρ τ V)
  apply le_trans (le_of_eq ((amplitude h t₀.aux (tensorOp f g) V).trans k.symm))
  exact y.trans_eq (by unfold Setup.profile LocalError.bound;ring)

lemma upgrade (x y : Site d) (q p : ℕ) :
    width x y ^ q ≤ width x y ^ (q+p+q) :=
  pow_le_pow_right₀ (le_trans (by norm_num) (Weight.three x y)) (by omega)

lemma enough (d p q : ℕ) : q ≤ order d p q := by unfold order index;omega

end Gibbs.Skew
