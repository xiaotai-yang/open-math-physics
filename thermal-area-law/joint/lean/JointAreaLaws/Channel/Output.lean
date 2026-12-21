import JointAreaLaws.Channel.Marker

/-! At fixed physical core endpoints, a whole time history is one operator on the window histories. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process
variable {X Y : Type} [Fintype X] [DecidableEq X] {n : ℕ}

def pairAt (x : Fin n → X) (a : Fin n → Y) (t : Fin n) := (x t,a t)

def blockAt (F : Op (Fin n → X × Y)) (a b : Fin n → Y) :=
  Matrix.of fun x y => F (pairAt x a) (pairAt y b)

def output (n : ℕ) (x y : X) : Op (Fin n → X × Y) →ₗ[ℂ] Op (Fin n → Y) where
  toFun F := Matrix.of fun a b => stack (blockAt F a b) x y
  map_add' F G := by
    ext a b
    change stack (blockAt F a b + blockAt G a b) x y = _
    rw [map_add];rfl
  map_smul' c F := by
    ext a b
    change stack (c • blockAt F a b) x y = _
    rw [map_smul];rfl

def pure (C : Fin n → Op X) (W : Fin n → Op Y) :=
  tensor (fun t => matKron (C t) (W t))

theorem output_pure (x y : X) (C : Fin n → Op X) (W : Fin n → Op Y) :
    output n x y (pure C W) = ((List.ofFn C).prod x y) • tensor W := by
  ext a b
  have he : blockAt (pure C W) a b = tensor W a b • tensor C := by
    ext i j
    simp only [blockAt,pure,tensor_entry,of_apply,matKron,pairAt,Matrix.smul_apply,
      smul_eq_mul,prod_mul_distrib];ring
  change stack (blockAt (pure C W) a b) x y = _
  rw [he,map_smul,stack_tensor,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem output_marker (x y : X) (hn : 0 < n) (C : Op X) (W : Fin n → Op Y) :
    output n x y (marker W C) = C x y • tensor W := by
  change output n x y (pure (point C) W) = _
  rw [output_pure,point_prod C hn]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq Y]

omit [DecidableEq Y] in
theorem output_mix (x y : X) (hn : 0 < n) (W : A → B → Fin n → Op Y) (l : A → ℝ)
    (r : B → ℝ) (M : Kernel.Table A B X) :
    output n x y (mix W l r M) =
      ∑ a,∑ b,((l a:ℂ)*r b*M a b x y) • tensor (W a b) := by
  simp only [mix,map_sum,map_smul,output_marker _ _ hn,smul_smul]

theorem output_one (x y : X) :
    output n x y (1:Op (Fin n → X × Y)) = (1:Op X) x y • (1:Op (Fin n → Y)) := by
  have he := output_pure x y (fun _ : Fin n => (1:Op X)) (fun _ => (1:Op Y))
  simpa [pure,matKron_one,tensor_one] using he


end JointAreaLaws.Channel
