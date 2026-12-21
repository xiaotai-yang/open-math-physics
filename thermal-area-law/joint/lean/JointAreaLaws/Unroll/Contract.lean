import JointAreaLaws.Unroll.Match

/-! The cyclic product with the two padded labels at each bond implements the normalized partial trace. Matching the target sites leaves exactly one independent sum over spectator configurations. -/
noncomputable section
namespace JointAreaLaws.Unroll
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Ribbon
variable {d R t : ℕ} {M : Mode} (j : Job M d R t)

variable {A : Type} [Fintype A] [DecidableEq A]

def multiplicity (g : Place j) := Fintype.card (Spare j.Λ R (width j) (rows j) g)
def localScale (q : ℚ) (g : Place j) := q/(multiplicity j g:ℚ)

theorem multiplicity_prod :
    ∏ g,multiplicity j g = Fintype.card (Aux j.Λ R (width j) (rows j)) :=
  Fintype.card_pi.symm

theorem scale_prod (q : ℚ) :
    ∏ g : Place j,(localScale j q g:ℂ) =
      (q:ℂ)^rows j * (Fintype.card (Aux j.Λ R (width j) (rows j)):ℂ)⁻¹ := by
  simp only [localScale,Rat.cast_div,Rat.cast_natCast,prod_div_distrib,prod_const,card_univ,
    Place,Fintype.card_fin,← Nat.cast_prod,multiplicity_prod]
  rw [div_eq_mul_inv]

theorem trace_reduction {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (e : Z ≃ X × Y)
    (M : Op Z) (x y : X) :
    (∑ u,∑ v,truth (((e u).1 = x ∧ (e v).1 = y) ∧ (e u).2 = (e v).2)*M u v) =
    Remove.sumOut e M x y := by
  classical
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [← e.symm.sum_comp (fun v => _ * M _ v)]
  simp only [Fintype.sum_prod_type,Equiv.apply_symm_apply,truth,ite_mul,one_mul,zero_mul,
    ite_and,sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    mem_univ,if_true,Remove.sumOut,of_apply]

theorem selected_sum (hr : 0 < R) (x y : j.Λ.Config) (M : Op (System j)) :
    (∑ f : Place j → Double j,
      truth (∀ g,selects j hr x y g (f g)) * M (fun g => (f g).1) (fun g => (f g).2)) =
    Remove.sumOut (unpack j hr) M x y := by
  let e : (Place j → Double j) ≃ System j × System j :=
    Equiv.arrowProdEquivProdArrow _ _ _
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,← trace_reduction]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  exact congrArg (fun P => truth P * M u v) (propext (all j hr x y u v))

def portion (P : Chain j A) (g : Place j) (a b : Double j) : Op A :=
  Matrix.of fun i k => value (P g i k (weave a.1 b.1) (weave a.2 b.2))

def layer (hr : 0 < R) (q : ℚ) (P : Chain j A) (x y : j.Λ.Config)
    (g : Place j) (a b : Double j) :=
  ((localScale j q g:ℂ) * truth (selects j hr x y g a)) • portion j P g a b

def step (hr : 0 < R) (q : ℚ) (P : Chain j A) (x y : j.Λ.Config) (g : Place j) :
    Op (Bond j A) := Matrix.of fun a b => layer j hr q P x y g a.1 b.1 a.2 b.2

omit [DecidableEq A] in
theorem total (hr : 0 < R) (q : ℚ) (P : Chain j A) (x y : j.Λ.Config) :
    Loop.value (finRotate (rows j)) (step j hr q P x y) =
      Normalize.output j hr q (result j P) x y := by
  refine (Loop.products (finRotate (rows j)) (layer j hr q P x y)).trans ?_
  unfold layer
  simp_rw [Loop.constants,prod_mul_distrib,scale_prod,truth_prod]
  rw [Normalize.output,Remove.average,smul_smul,Matrix.smul_apply,smul_eq_mul]
  have ht := selected_sum j hr x y (result j P)
  unfold unpack at ht
  rw [← ht]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_assoc]
  congr 2
  exact (material_entry (finRotate (rows j)) P (fun g => (f g).1) (fun g => (f g).2)).symm


end JointAreaLaws.Unroll
