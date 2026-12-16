import Gibbs.Shift.Readout

/-! # Reading the column correction as an ordinary row -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

def unpack (Z : Matrix μ κ ℂ) : Op (μ × κ) →L[ℝ] Matrix μ κ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => act M Z
    map_add' := fun M N => act_add M N Z
    map_smul' := fun a M => by unfold act;rw [Matrix.smul_mul];rfl }

def flip : Matrix μ κ ℂ →L[ℝ] Matrix κ μ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => Xᴴ
    map_add' := fun X Y => conjTranspose_add X Y
    map_smul' := fun a X => by rw [conjTranspose_smul,star_trivial,RingHom.id_apply] }

lemma unique (p : (LogBound.sum D F).PosDef) (h : t ∈ Set.Icc (0:ℝ) 1)
    (e : sides D F t W = Z) : W = solve D F t Z := by
  apply vec_inj
  rw [solve,vec_act,←e,←represents,←Matrix.mul_assoc,Loewner.left p h,Matrix.one_mul]

lemma backwards (p : D.PosDef) (q : F.PosDef) (k : H.IsHermitian)
    (h : t ∈ Set.Icc (0:ℝ) 1) (W : Matrix μ κ ℂ) :
    (solve D F t (W*H))ᴴ = solve F D t (H*Wᴴ) := by
  apply unique (sum_pd q p.posSemidef) h
  rw [←adj p.isHermitian q.isHermitian,solves (sum_pd p q.posSemidef) h,conjTranspose_mul,k.eq]

lemma readout' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (p : D.PosDef) (q : T.PosSemidef) (k : 0 ≤ G)
    (u : G ≤ D) (v : 0 ≤ b) (c : ContinuousOn f (Set.uIcc (0:ℝ) 1))
    (r : E →L[ℝ] Matrix μ κ ℂ)
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ W : Matrix μ κ ℂ,
      r (f t) = solve D T t (G*W) ∧ gap t * ‖W‖ ≤ b) :
    matHsNorm (r (∫ t in (0:ℝ)..1, f t)) ≤ 2*b*√(Envelope.mass G) := by
  let L := Energy.ofHermitian D p.isHermitian
  have z : L.mat = D := Energy.ofHermitian_mat _ _
  exact readout (L := L) (z.symm ▸ p) q k (z.symm ▸ u) v c r (by rwa [z])

end Gibbs.Shift
