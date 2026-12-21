import ThermalSeparability.Columns.Reset

/-! The reset uses just one angle. Its analytic continuation by a real
half-step is the adjoint with the two labels swapped. This controls
the row norm at the same cost as the column norm. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

def reset (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) (i : A × A) :=
  α ρ P (z+1/2) * link B i * β ρ P (-(1/2)) * α ρ P (-z)

theorem beta_comm (ρ : State (A × B)) (P : Powers.Site B) (i : A × A) (z : ℂ) :
    Commute (link B i) (β ρ P z) := by
  rw [β,liftPower,P.skip_inc];exact link_comm _ _

theorem reset_axis (ρ : State (A × B)) (P : Powers.Site B) (t : ℝ) :
    reset ρ P (axis t) = paired (putBack ρ P t) (takeOut ρ P t) := by
  funext i
  rw [paired,putBack,takeOut,reset,show axis t + 1/2 = edge t by
    unfold axis edge line;push_cast;ring]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (β _ _ (-edge t)),← (beta_comm ..).eq,
    Matrix.mul_assoc,←Matrix.mul_assoc (β _ _ (-edge t))]
  have e : β ρ P (-edge t) * β ρ P (axis t) = β ρ P (-(1/2)) := by
    rw [β,β,lp_mul,show -edge t + axis t = -(1/2) by unfold axis edge line;push_cast;ring]
    rfl
  rw [e]

theorem reset_iso (hp : ρ.Faithful) (P : Powers.Site B) (t : ℝ) :
    Iso (reset ρ P (axis t)) := by
  rw [reset_axis]; exact paired_iso (put_iso hp _ _) (take_unit hp _ _)

theorem reset_shift (ρ : State (A × B)) (P : Powers.Site B) (t : ℝ) (i : A × A) :
    reset ρ P (axis t - 1/2) i = (reset ρ P (axis t) i.swap)ᴴ := by
  have e : (α ρ P (-axis t))ᴴ = α ρ P (axis t) := by
    rw [α,lp_star,show star (-axis t) = axis t by simp [axis]];rfl
  have f : (α ρ P (axis t + 1/2))ᴴ = α ρ P (-(axis t-1/2)) := by
    rw [α,lp_star,show star (axis t+1/2) = -(axis t-1/2) by simp [axis];ring];rfl
  have g : (β ρ P (-(1/2)))ᴴ = β ρ P (-(1/2)) := by
    rw [β,lp_star,show star (-(1/2):ℂ) = -(1/2) by norm_num]
  rw [reset,sub_add_cancel,reset,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,e,f,g,
    link_adj,Prod.swap_swap]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (link B _),(beta_comm ..).eq,Matrix.mul_assoc]

theorem reset_row (hp : ρ.Faithful) (P : Powers.Site B) (t : ℝ) :
    Iso (reverse (reset ρ P (axis t-1/2))) := by
  apply Iso.of_sum
  simp only [reverse,reset_shift,conjTranspose_conjTranspose]
  exact ((Equiv.prodComm A A).sum_comp (fun i =>
    (reset ρ P (axis t) i)ᴴ * reset ρ P (axis t) i)).trans (reset_iso hp _ _).sum

theorem link_inside (P : Powers.Site B) (i : A × A) : (P.add A).Contains (link B i) := by
  let M := Matrix.single i.1 i.2 (1:ℂ)
  refine ⟨M ⊗ₖ (1:Op P.L),?_⟩
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  rw [P.add_apply,link,fst_eq,kroneckerMap_apply,kroneckerMap_apply]
  change M _ _ * _ * _ = M _ _ * _
  have he : x = y ↔ (P.split.symm x).1 = (P.split.symm y).1 ∧
      (P.split.symm x).2 = (P.split.symm y).2 :=
    (P.split.symm.injective.eq_iff).symm.trans Prod.ext_iff
  simp only [one_apply,he]
  split_ifs <;> simp <;> tauto

theorem reset_inside (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) (i : A × A) :
    (P.add A).Contains (reset ρ P z i) :=
  (((α_support ..).mul (link_inside _ _)).mul (β_support ..)).mul (α_support ..)

theorem reset_diff (h : ρ.Faithful) (P : Powers.Site B) (i : A × A) :
    Differentiable ℂ (fun z => reset ρ P z i) := by
  have d := lp_diff h (P.add A)
  exact (((d.comp (differentiable_id.add (differentiable_const _))).mul
    (differentiable_const _)).mul (differentiable_const _)).mul (d.comp differentiable_id.neg)

end ThermalSeparability.Rotation
