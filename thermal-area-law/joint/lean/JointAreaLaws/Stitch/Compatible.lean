import JointAreaLaws.Stitch.Bridge
import JointAreaLaws.Cells.Place

/-! An energy inequality for two states with a common window. The bound is independent of the dimensions of the exteriors. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  {k u : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
  {b : ℝ}

theorem ren_le {M N : Op X} (h : M ≤ N) (e : Y ≃ X) : renameOp e M ≤ renameOp e N := by
  rw [Matrix.le_iff,← map_sub]
  exact (Matrix.le_iff.mp h).submatrix _

theorem common_mean (τ : State V) (M : Op V) :
    form (Cells.rightOp V V M) (vector τ) = (τ.mean M).re := by
  rw [Cells.right_eq,Decode.last_form,← root_mean];rfl

variable [Nonempty X] [Nonempty Y] [Nonempty V] [∀ i,Nonempty (W i)]
  {M : Op (Space X Y W)}

theorem compress {L : Op (V × X)} {R : Op (V × Y)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hm : M.IsHermitian)
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : 8*u+1 ≤ k)
    (h : 0 ≤ splitEnd L R M) :
    ((-Replica.tax (Aux V X Y W) b u:ℝ):ℂ) • (1:Op _) ≤ openEnd L R M := by
  have he : (0:ℂ) • (1:Op _) ≤ Replica.separate (widen V X Y W M)
      (leftOp _ _ L) (placeL V X Y R) := by
    rw [zero_smul,separate_eq];exact (onFactor_psd _ h.posSemidef).nonneg
  have hh := Replica.compare (a := 0) (widen_local V hs)
    ((embed_norm _ _).trans hc) (embed_hermitian _ hm)
    (embed_hermitian _ hl) (embed_hermitian _ hr) hu hk (by rwa [Complex.ofReal_zero])
  rw [shared_eq,zero_sub] at hh
  have hj := ren_le hh (oneView V X Y W).symm
  rwa [Cells.ren_cancel,map_smul,map_one] at hj

abbrev Double (X Y : Type) {k : ℕ} (W : Fin k → Type) := Aux (Space X Y W) X Y W

theorem compatible {L : Op (A × X)} {R : Op (B × Y)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hm : M.IsHermitian)
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : 8*u+1 ≤ k)
    (h : 0 ≤ total (extend A (fstView X Y W) L) (extend B (sndView X Y W) R) M)
    (ρ : State (A × Space X Y W)) (σ : State (B × Space X Y W))
    (τ : State (Space X Y W)) (ht : τ.Faithful)
    (hρ : (right ρ).mat = τ.mat) (hσ : (right σ).mat = τ.mat) :
    -Replica.tax (Double X Y W) b u ≤
      (ρ.mean (extend A (fstView X Y W) L)).re +
      (σ.mean (extend B (sndView X Y W) R)).re + (τ.mean M).re := by
  let U := recover ρ τ ht hρ
  let J := recover σ τ ht hσ
  have hp := pull_positive (fstView X Y W) (sndView X Y W) U J h
  have he := compress (U.star hl) (J.star hr) hm hs hc hu hk hp
  have hv := Wire.to_form he (vector τ)
  rw [openEnd,form_scale,form_one,full_mass,mul_one,form_add,form_add,
    ← U.pull_extend,← J.pull_extend,common_mean] at hv
  have hu' : Recovered ρ τ U := recovered _ _ _ _
  have hj' : Recovered σ τ J := recovered _ _ _ _
  rwa [Lift.test hu',Lift.test hj'] at hv

theorem double_card (X Y : Type) [Fintype X] [Fintype Y] (W : Fin k → Type)
    [∀ i,Fintype (W i)] :
    (Fintype.card (Double X Y W):ℝ) = (Fintype.card (Space X Y W):ℝ)^2 := by
  simp only [Double,Aux,Space,Fintype.card_prod,Nat.cast_mul];ring


end JointAreaLaws.Stitch
