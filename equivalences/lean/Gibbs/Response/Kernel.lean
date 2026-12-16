import Gibbs.Response.Patches
import Gibbs.Separation.Empty
import Gibbs.Static.Covariance

/-! # A summable covariance bound between arbitrary fixed windows -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]
variable {x y : Site d} {U V : Region d} {i : I ⊆ Λ}

open Separation

def envelope (d ℓ : ℕ) (C c : ℝ) :=
  (2+C*vol d ℓ*vol d ℓ)*exp (c*(2*ℓ+1))

lemma envelope_pos (d ℓ : ℕ) (h : 0 < C) (c : ℝ) : 0 < envelope d ℓ C c := by
  have := vol_pos d ℓ
  unfold envelope
  positivity

lemma location (p : 0 < c) (k ℓ : ℕ) :
    exp (-c*((k-(2*ℓ+1):ℕ):ℝ)) ≤ exp (c*(2*ℓ+1))*exp (-c*k) := by
  rw [← exp_add,exp_le_exp]
  have s : (k:ℝ) ≤ ((k-(2*ℓ+1):ℕ):ℝ) + (2*(ℓ:ℝ)+1) := by
    exact_mod_cast (show k ≤ k-(2*ℓ+1)+(2*ℓ+1) by omega)
  linarith [mul_le_mul_of_nonneg_left s p.le]

omit [Nonempty μ] in
lemma kernel (h : Covariant F C c) (p : 0 < C) (q : 0 < c) (m : H ∈ F)
    (j : x ∈ H.sites) {Y : Op (Bits (patch H.sites ℓ x))}
    {Z : Op (Bits (patch H.sites ℓ y))} (u : ‖Y‖ ≤ 1) (v : ‖Z‖ ≤ 1) :
    ‖covariance H.target (embed H.sites ℓ x Y) (embed H.sites ℓ y Z)‖ ≤
      envelope d ℓ C c * Gibbs.decay c (singleton_nonempty x) y := by
  let k := radius (singleton_nonempty x) y
  let r := k - (2*ℓ+1)
  have w := (vol_pos d ℓ).le
  rw [envelope,Gibbs.decay,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (location q k ℓ) (by positivity))
  by_cases t : 2*ℓ < k
  · have g := h H m _ _ hood_sub hood_sub (nonempty_patch ℓ j) r
      (separated (by change 2*ℓ+r < k;unfold r;omega)) Y Z
    have b (z) : ((patch H.sites ℓ z).card:ℝ) ≤ vol d ℓ :=
      (Nat.cast_le.mpr (size_patch _ _ _)).trans_eq (vol_cast d ℓ)
    refine g.trans ?_
    refine (mul_le_of_le_one_right (by positivity) v).trans ?_
    refine (mul_le_of_le_one_right (by positivity) u).trans ?_
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (b x) p.le) (b y)
      (by positivity) (by positivity)) (le_add_of_nonneg_left zero_le_two)
  have e : r = 0 := by unfold r;omega
  refine (covariance_bound _ _ _).trans ?_
  change _ ≤ (2+C*vol d ℓ*vol d ℓ)*exp (-c*r)
  rw [e,Nat.cast_zero,mul_zero,exp_zero,mul_one]
  refine (mul_le_of_le_one_right (by positivity) ((embed_norm _ _).trans v)).trans ?_
  exact (mul_le_of_le_one_right zero_le_two ((embed_norm _ _).trans u)).trans
    (le_add_of_nonneg_right (by positivity))

end Gibbs.Response
