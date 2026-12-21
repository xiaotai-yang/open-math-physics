import ThermalSeparability.Columns.Basic

/-! Matrix units move an old A-index to the output register. The
two independent indices are the old A and the mirror of the new A. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

variable (B) in
def link (i : A × A) : Op (A × B) := fstOp A B (Matrix.single i.1 i.2 1)

def paired (D M : Op (A × B)) (i : A × A) := D * link B i * M

omit [Nonempty A] in
theorem link_adj (i : A × A) : (link B i)ᴴ = link B i.swap := by
  rw [link,←embed_star,conjTranspose_single,star_one];rfl

omit [Nonempty A] in
theorem link_comm (i : A × A) (T : Op B) :
    Commute (link B i) (sndOp A B T) :=
  (fst_snd _ _).trans (snd_fst _ _).symm

omit [Nonempty A] in
theorem link_apply (i : A × A) (x y : A × B) :
    link B i x y = if i.1=x.1 ∧ i.2=y.1 ∧ x.2=y.2 then 1 else 0 := by
  rw [link,fst_eq,kroneckerMap_apply,single_apply,one_apply]
  split_ifs <;> simp <;> grind

omit [Nonempty A] in
theorem link_corner (M : Op (A × B)) (i : A × A) (x y : A × B) :
    ((link B i)ᴴ * M * link B i) x y =
      if i.2=x.1 ∧ i.2=y.1 then M (i.1,x.2) (i.1,y.2) else 0 := by
  rw [link_adj]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,link_apply,ite_and,ite_mul,mul_ite]
  split_ifs <;> rfl

omit [Nonempty A] in
theorem twirl (M : Op (A × B)) :
    ∑ i, (link B i)ᴴ * M * link B i = sndOp A B (matPtrace1 M) := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  simp [link_corner,snd_eq,kroneckerMap_apply,matPtrace1,one_apply,ite_and,ite_mul]

omit [Nonempty A] in
theorem paired_cross (X Y U V : Op (A × B)) :
    (col (paired X U))ᴴ * col (paired Y V) =
      Uᴴ * sndOp A B (matPtrace1 (Xᴴ * Y)) * V := by
  rw [col_cross,←twirl,Matrix.mul_sum,Matrix.sum_mul]
  simp only [paired,conjTranspose_mul,Matrix.mul_assoc]

omit [Nonempty A] in
theorem paired_iso {X U : Op (A × B)} (h : matPtrace1 (Xᴴ*X) = 1)
    (k : U ∈ unitaryGroup _ ℂ) : Iso (paired X U) := by
  rw [Iso,paired_cross,h,map_one,mul_one,unitaryGroup_conjTranspose_mul k]

omit [Nonempty A] in
theorem paired_norm {X : Op (A × B)} (h : matPtrace1 (Xᴴ*X) = 1)
    (U : Op (A × B)) (ρ : State (A × B)) :
    Columns.size ρ (paired X U) = matHsNorm (U*ρ.eval sqrt) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change Columns.size ρ (paired X U) ^ 2 = _
  rw [Columns.size_sq,paired_cross,h,map_one,mul_one,state_norm]

omit [Nonempty A] in
theorem paired_right_sub (D U V : Op (A × B)) :
    paired D U - paired D V = paired D (U-V) := by
  funext i
  rw [Pi.sub_apply,paired,paired,paired,Matrix.mul_sub]

omit [Nonempty A] in
theorem paired_left_sub (D E U : Op (A × B)) :
    paired D U - paired E U = paired (D-E) U := by
  funext i
  rw [Pi.sub_apply,paired,paired,paired,Matrix.sub_mul,Matrix.sub_mul]

theorem beta_eq (hp : ρ.Faithful) (P : Powers.Site B) (z : ℂ) :
    β ρ P z = (P.add A).inc (sndOp A P.L (cp (right ((P.add A).red ρ)) z)) := by
  have h := (P.skip_red ρ).trans (P.add_red ρ).symm
  rw [β,liftPower,cp_exp ((P.skip A).faithful hp),cp_exp (faithful_right ((P.add A).faithful hp)),
    ((P.skip A).red ρ).eval_congr _ h,P.skip_inc,P.add_snd];rfl

theorem put_local (hp : ρ.Faithful) (P : Powers.Site B) (v : ℝ) :
    putBack ρ P v = (P.add A).inc (Transfer.jointColumn ((P.add A).red ρ) (edge v)) := by
  rw [putBack,beta_eq hp,Transfer.jointColumn]
  exact (map_mul (P.add A).inc _ _).symm

theorem put_iso (hp : ρ.Faithful) (P : Powers.Site B) (v : ℝ) :
    matPtrace1 ((putBack ρ P v)ᴴ * putBack ρ P v) = 1 := by
  rw [put_local hp,←embed_star,←map_mul]
  erw [Typical.ptr_local,Transfer.joint_isometry ((P.add A).faithful hp) (edge_re v),map_one]

end ThermalSeparability.Rotation
