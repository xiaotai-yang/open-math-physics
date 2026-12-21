import JointAreaLaws.Boundary.Estimate

/-! Histories for a fixed virtual label. The weight bound is independent of the number of paths in an uncompressed expansion. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel
variable {X Y Z A : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype A] [DecidableEq A] {m d n : ℕ} {u v : ℝ}

def withLeft (P : Op (Fin m → X)) : Op (Fin m → Y) →ₗ[ℂ] Op (Fin m → X × Y) where
  toFun Q := joint P Q
  map_add' M N := by ext;simp only [joint_entry,Matrix.add_apply,mul_add]
  map_smul' c M := by ext;simp only [joint_entry,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def withRight (Q : Op (Fin m → Y)) : Op (Fin m → X) →ₗ[ℂ] Op (Fin m → X × Y) where
  toFun P := joint P Q
  map_add' M N := by ext;simp only [joint_entry,Matrix.add_apply,add_mul]
  map_smul' c M := by ext;simp only [joint_entry,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply];ring

omit [Nonempty X] [Nonempty Y] in
theorem join {P : Op (Fin m → X)} {Q : Op (Fin m → Y)}
    (hp : Bound history P u) (hq : Bound history Q v) (hv : 0 ≤ v) :
    Bound history (joint P Q) (u*v) := by
  apply hp.map (withRight Q) _ hv
  rintro _ ⟨U,hu,rfl⟩
  have h : Bound history (joint (tensor U) Q) (v*1) := by
    apply hq.map (withLeft (tensor U)) _ zero_le_one
    rintro _ ⟨V,hV,rfl⟩
    apply atom
    exact ⟨fun i => matKron (U i) (V i),fun i =>
      (op_kron_le _ _).trans (mul_le_one₀ (hu i) (opNorm_nonneg _) (hV i)),(joint_tensor _ _).symm⟩
  rw [mul_one] at h;exact h

def mark (m : ℕ) (C : Op X) (W : Op (Fin m → Y)) :=
  joint (tensor (point C : Fin m → Op X)) W

omit [Nonempty Y] in
theorem mark_bound {W : Op (Fin m → Y)} (hw : Bound history W u) (C : Op X) (hm : 0 < m) :
    Bound history (mark m C W) (u*‖C‖) := by
  apply hw.map (withLeft (tensor (point C))) _ (norm_nonneg _)
  rintro _ ⟨V,hV,rfl⟩
  change Bound _ (joint _ _) _
  rw [← joint_tensor]
  exact marker_bound V C hm hV

omit [Nonempty X] [Nonempty Y] in
theorem output_mark (C : Op X) (W : Op (Fin m → Y)) (hm : 0 < m) (x y : X) :
    output m x y (mark m C W) = C x y • W := by
  suffices (output m x y).comp (withLeft (Y := Y) (tensor (point C))) =
      (C x y) • (LinearMap.id : Op (Fin m → Y) →ₗ[ℂ] Op (Fin m → Y)) from
    DFunLike.congr_fun this W
  apply tensor_ext
  intro A
  change output m x y (joint _ (tensor A)) = C x y • tensor A
  rw [← joint_tensor]
  exact output_marker _ _ hm _ _

theorem col_bound {U : Matrix A (Fin d) ℂ} (h : opNorm U ≤ 1) (i : Fin d) :
    len (fun a => U a i) ≤ 1 := by
  let v : Fin d → ℂ := Pi.single i 1
  have hv : len v = 1 := by
    apply (sq_eq_sq₀ (Wire.len_nn _) zero_le_one).mp
    simp [len_sq,mass,v,Pi.single_apply,apply_ite norm]
  have hu := (opNorm_mulVec_le U (WithLp.toLp 2 v)).trans
    (mul_le_one₀ h (Wire.len_nn _) hv.le)
  change len (U *ᵥ (Pi.single i (1:ℂ))) ≤ 1 at hu
  rw [mulVec_single_one] at hu
  exact hu

omit [Nonempty X] in
theorem wing_bound {l : Fin d → ℝ} {L : Fin d → Op X} {U : Matrix (Path (Fin d) n) (Fin d) ℂ}
    (i : Fin d) (hl : Bounded l u) (hL : ∀ i,‖L i‖ ≤ 1) (hu : len (fun a => U a i) ≤ 1) :
    Bound history (wing n l L U i) (exp (ticks n*u)) := by
  have he := end_mass (exp_pos _).le (hl.repeat n) hu
  have hh := Bound.sum univ _ _ fun a _ =>
    (atom (S := history) (x := tensor (L ∘ flat (Fin d) n a)) ⟨_,fun _ => hL _,rfl⟩).smul
      ((weights l n a:ℂ)*U a i)
  apply hh.mono
  simp only [mul_one,norm_mul,mul_comm ‖(_ : ℂ)‖ ‖U _ i‖]
  exact he


end JointAreaLaws.Boundary
