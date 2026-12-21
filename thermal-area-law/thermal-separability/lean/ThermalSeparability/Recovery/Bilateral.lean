import ThermalSeparability.Recovery.One

/-!
# Two emitting memories

Discarding the two emissions after each round gives a simpler proof
than keeping two lists. The information drop in that round is exactly
the quantity in the dimension-free PPT lemma.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B U V E F : Type}
  [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
  [DecidableEq E] [DecidableEq F]

omit [Fintype A] [Fintype B] [DecidableEq U] [DecidableEq V] in
omit [Fintype A] [Fintype B] [DecidableEq U] [DecidableEq V] in
theorem two_iso {L : Matrix U A ℂ} {R : Matrix V B ℂ}
    (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) : (L ⊗ₖ R)ᴴ * (L ⊗ₖ R) = 1 := by
  rw [conjTranspose_kronecker,←mul_kronecker_mul,hl,hr,one_kronecker_one]

theorem via_pair_mean (ρ : State (A × B)) {L : Matrix U A ℂ} {R : Matrix V B ℂ}
    (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) (X : Op U) (Y : Op V) :
    (via ρ (two_iso hl hr)).mean (X ⊗ₖ Y) = ρ.mean ((Lᴴ * X * L) ⊗ₖ (Rᴴ * Y * R)) := by
  rw [State.mean,via_mat,conjTranspose_kronecker,Matrix.mul_assoc,trace_mul_cycle,
    ← mul_kronecker_mul,← mul_kronecker_mul,trace_mul_comm]
  rfl

theorem via_mean (ρ : State A) {L : Matrix U A ℂ} (hl : Lᴴ * L = 1) (X : Op U) :
    (via ρ hl).mean X = ρ.mean (Lᴴ * X * L) := by
  rw [State.mean,via_mat,Matrix.mul_assoc,trace_mul_cycle,trace_mul_comm]
  rfl

theorem via_pair_info (ρ : State (A × B)) {L : Matrix U A ℂ} {R : Matrix V B ℂ}
    (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) :
    mutualInfo (via ρ (two_iso hl hr)) = mutualInfo ρ := by
  have h₁ : (left (via ρ (two_iso hl hr))).mat = (via (left ρ) hl).mat := by
    apply State.mat_ext
    intro X
    rw [left_mean,via_pair_mean ρ hl hr,Matrix.mul_one,hr,via_mean,left_mean]
  have h₂ : (right (via ρ (two_iso hl hr))).mat = (via (right ρ) hr).mat := by
    apply State.mat_ext
    intro X
    rw [right_mean,via_pair_mean ρ hl hr,Matrix.mul_one,hl,via_mean,right_mean]
  rw [mutualInfo,S_congr h₁,S_congr h₂,via_entropy,via_entropy,via_entropy]
  rfl

theorem memory_info (ρ : State ((U × E) × (V × F))) :
    mutualInfo (right (regroup ρ)) ≤ mutualInfo ρ := by
  let ν := pairRight ρ
  let τ := pairRight (flipState ν)
  have he : (right (regroup ρ)).mat = (flipState τ).mat := by
    ext ⟨e,f⟩ ⟨e',f'⟩ : 1
    simp only [right_mat,regroup,flipState,State.relabel_mat,matPtrace1,submatrix_apply,
      Fintype.sum_prod_type,τ,ν,pairRight_mat]
    rfl
  rw [mi_congr he,flip_info]
  exact (pairRight_info _).trans ((flip_info ν).trans_le (pairRight_info _))

theorem memory_test (ρ : State ((U × E) × (V × F))) (X : Op E) (Y : Op F) :
    (right (regroup ρ)).mean (X ⊗ₖ Y) = ρ.mean (sndOp U E X ⊗ₖ sndOp V F Y) := by
  rw [right_mean,←together_mean ρ (sndOp U E X) (sndOp V F Y)]
  congr 1
  ext ⟨⟨i,j⟩,⟨e,f⟩⟩ ⟨⟨k,l⟩,⟨g,h⟩⟩ : 1
  rw [snd_eq,snd_eq]
  change (1:Op (U×V)) (i,j) (k,l) * (X e g * Y f h) =
    (1:Op U) i k * X e g * ((1:Op V) j l * Y f h)
  simp only [Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

namespace Recovery

structure Emitters (A B U V : Type) [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [DecidableEq A] [DecidableEq B] where
  L : Matrix (U × A) A ℂ
  R : Matrix (V × B) B ℂ
  left : Lᴴ * L = 1
  right : Rᴴ * R = 1

namespace Emitters
variable (P : Emitters A B U V)

def apply (ρ : State (A × B)) := via ρ (two_iso P.left P.right)
def out (ρ : State (A × B)) := JointAreaLaws.left (regroup (P.apply ρ))
def next (ρ : State (A × B)) := JointAreaLaws.right (regroup (P.apply ρ))

theorem delta_eq (ρ : State (A × B)) :
    Transfer.delta (P.apply ρ) = mutualInfo ρ - mutualInfo (P.next ρ) := by
  rw [Transfer.delta, apply, via_pair_info ρ P.left P.right];rfl

theorem next_le (ρ : State (A × B)) : mutualInfo (P.next ρ) ≤ mutualInfo ρ :=
  (memory_info (P.apply ρ)).trans_eq (via_pair_info ρ P.left P.right)

theorem output_le (ρ σ : State (A × B)) : dist₁ (P.out ρ) (P.out σ) ≤ dist₁ ρ σ :=
  (dist₁.left_le _ _).trans ((dist₁.relabel _ _ _).trans_le (dist₁.via_le ρ σ (two_iso P.left P.right)))

theorem residual_le (ρ σ : State (A × B)) : dist₁ (P.next ρ) (P.next σ) ≤ dist₁ ρ σ :=
  (dist₁.right_le _ _).trans ((dist₁.relabel _ _ _).trans_le (dist₁.via_le ρ σ (two_iso P.left P.right)))

theorem iterate_distance (ρ : State (A × B)) (j : ℕ) :
    dist₁ ρ (P.next^[j] ρ) ≤ j * dist₁ ρ (P.next ρ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact (dist₁.triangle _ (P.next ρ) _).trans
      ((add_le_add le_rfl ((P.residual_le _ _).trans ih)).trans_eq (by ring))

end Emitters
end Recovery
end ThermalSeparability
