import JointAreaLaws.Step.Buffer

/-! The log-partition shift makes a local remainder positive. Its size depends only on the local norm and dimension. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch Cells Search
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]

theorem pressure_zero (X : Type) [Fintype X] [DecidableEq X] :
    pressure (0:Op X) = log (Fintype.card X) := by simpa using logZ (zeroEnergy X)

theorem pressure_size {K : Op X} (h : K.IsHermitian) :
    |pressure K| ≤ log (Fintype.card X)+‖K‖ := by
  have hp : 0 ≤ log (Fintype.card X) := log_nonneg (Kernel.dim_one X)
  have hu := pressure_lipschitz h (show (0:Op X).IsHermitian from isHermitian_zero)
  have hv := pressure_lipschitz (show (0:Op X).IsHermitian from isHermitian_zero) h
  rw [pressure_zero,zero_sub,norm_neg] at hu
  rw [pressure_zero,sub_zero] at hv
  rw [abs_le];constructor <;> linarith

theorem positive_shift {K : Op X} (h : K.IsHermitian) :
    0 ≤ K + (pressure K:ℂ) • (1:Op X) := by
  obtain ⟨E,c,he,hp,hz⟩ := Replica.bottom K h
  have hu := log_nonneg hz
  rw [← logZ E,he,shift h] at hu
  have ht : 0 ≤ ((pressure K+c:ℝ):ℂ) • (1:Op X) := by
    exact (Matrix.PosSemidef.one.smul (by exact_mod_cast hu : (0:ℂ) ≤ _)).nonneg
  have hh := add_nonneg hp ht
  rw [he,Complex.ofReal_add,add_smul] at hh
  convert hh using 1;abel

structure Pair (Y Z : Type) where
  L : Op Y
  R : Op Z

namespace Pair

def herm (P : Pair Y Z) := P.L.IsHermitian ∧ P.R.IsHermitian
def small (P : Pair Y Z) (b : ℝ) := ‖P.L‖ ≤ b ∧ ‖P.R‖ ≤ b
def zero (Y Z : Type) : Pair Y Z := ⟨0,0⟩
def sum (P : Pair Y Z) := combine P.L P.R

def before (P : Pair Y Z) (K : Op (X × Y × Z)) := couple K (-P.sum)

def price (soft : Bool) (P : Pair Y Z) (K : Op (X × Y × Z)) :=
  if soft then pressure (P.before K) else 0

def first (soft : Bool) (P : Pair Y Z) (K : Op (X × Y × Z)) :=
  P.L - (P.price soft K:ℂ) • (1:Op Y)

def deleted (soft : Bool) (P : Pair Y Z) (K : Op (X × Y × Z)) :=
  rightOp X _ (combine (P.first soft K) P.R)

def gain (soft : Bool) (P : Pair Y Z) (K : Op (X × Y × Z)) := K - P.deleted soft K

variable {P : Pair Y Z} {K : Op (X × Y × Z)} {b : ℝ}

omit [Nonempty Y] [Nonempty Z] in
theorem herm.total (hp : P.herm) : P.sum.IsHermitian := combine_h hp.1 hp.2
omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem herm.before (hp : P.herm) (hk : K.IsHermitian) : (P.before K).IsHermitian :=
  couple_h hk hp.total.neg

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem herm.first (hp : P.herm) (soft : Bool) (K : Op (X × Y × Z)) :
    (P.first soft K).IsHermitian := by
  apply hp.1.sub;rw [IsHermitian,conjTranspose_smul,conjTranspose_one,Complex.star_def,
    Complex.conj_ofReal]

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem herm.deleted (hp : P.herm) (soft : Bool) (K : Op (X × Y × Z)) :
    (P.deleted soft K).IsHermitian :=
  embed_hermitian _ (combine_h (hp.first soft K) hp.2)

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem deleted_eq (soft : Bool) (P : Pair Y Z) (K : Op (X × Y × Z)) :
    P.deleted soft K = rightOp X _ P.sum - (P.price soft K:ℂ) • 1 := by
  rw [deleted,sum,combine,combine,first,map_sub,map_smul,map_one,map_add,map_add,map_sub,
    map_smul,map_one];abel

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem gain_eq (soft : Bool) (P : Pair Y Z) (K : Op (X × Y × Z)) :
    P.gain soft K = P.before K + (P.price soft K:ℂ) • 1 := by
  rw [gain,deleted_eq,before,couple,map_neg];abel

theorem herm.positive (hp : P.herm) (hk : K.IsHermitian) : 0 ≤ P.gain true K := by
  rw [gain_eq];exact positive_shift (hp.before hk)

omit [Nonempty Y] [Nonempty Z] in
theorem small.sum (hp : P.small b) : ‖P.sum‖ ≤ 2*b :=
  (norm_combine _ _).trans ((add_le_add hp.1 hp.2).trans_eq (two_mul _).symm)

theorem price_bound (soft : Bool) (hp : P.herm) (hs : P.small b) (hk : K.IsHermitian) :
    |P.price soft K| ≤ log (Fintype.card (X × Y × Z)) + (‖K‖+2*b) := by
  have hu := pressure_size (hp.before hk)
  have he : ‖P.before K‖ ≤ ‖K‖+2*b := (norm_add_le _ _).trans (add_le_add le_rfl
    ((embed_norm _ _).trans (by rw [norm_neg];exact hs.sum)))
  unfold price;split
  · linarith
  rw [abs_zero];linarith [abs_nonneg (pressure (P.before K))]

end Pair


end JointAreaLaws.Field
