import Magnets.Islands.Decay

/-! # The site oscillation bound is insensitive to the size of the other components -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

variable {d : ℕ} {Λ I U : Region d} {H : Energy (Bits Λ)}
  {G : Energy (Bits I)} {J : Energy (Bits U)}
  {i : I ⊆ Λ} {j : U ⊆ Λ}

variable {S : Sample d} {r : I ⊆ S.sites} {γ C₀ m : ℝ}

variable {z : Site d}

lemma osc_tensor (p : z ∈ I) (X : Op (Bits I)) (Y : Op (Bits (Λ \ I)))
    (w : ℂ) :
    ‖osc Λ z (localOp i X * localOp sdiff_subset Y)‖ ≤
      2 * (‖X-w • 1‖ * ‖Y‖) := by
  let j := (sdiff_subset : Λ \ I ⊆ Λ)
  have a : osc Λ z (localOp i (X-w • 1) * localOp j Y) =
      osc Λ z (localOp i X * localOp j Y) := by
    rw [map_sub,map_smul,map_one,sub_mul,Matrix.smul_mul,one_mul,map_sub,map_smul,
      osc_off _ _ (fun k => (mem_sdiff.mp k).2 p),smul_zero,sub_zero]
  rw [← a]
  refine (osc_norm _ (i p) _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (norm_mul_le _ _).trans (mul_le_mul (embed_norm _ _) (embed_norm _ _)
    (norm_nonneg _) (norm_nonneg _))

lemma osc_product (h : Separate S r) (g : GapAt (dynamics (S.piece r)) (S.piece r).gibbs γ)
    (p : 0 ≤ t) (e : ‖(S.piece r).mat‖ ≤ C₀ * I.card) (u : z ∈ I)
    {X : Op (Bits I)} (a : ‖X‖ ≤ 1) (Y : Op (Bits (S.sites \ I))) :
    ‖osc S.sites z (flow S.sampler t (localOp r X * localOp sdiff_subset Y))‖ ≤
      32*exp (I.card * log 2 + 2*(C₀ * I.card) - γ*t) * ‖Y‖ := by
  rw [h.flow]
  apply (osc_tensor u _ _ ((S.piece r).gibbs.mean X)).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (bounded g p e a)
    (CKG.flow_bound _ _ p Y) (norm_nonneg _) (by positivity)) zero_le_two).trans_eq ?_
  ring

def growth (q : ℝ) := 3 * log 2 + 2*q

lemma growth_pos (p : 0 ≤ a) : 0 < growth a := by
  unfold growth
  linarith [log_pos (show (1:ℝ) < 2 by norm_num)]

lemma osc_site (h : Separate S r) (g : GapAt (dynamics (S.piece r)) (S.piece r).gibbs γ)
    (p : 0 ≤ t) (e : ‖(S.piece r).mat‖ ≤ C₀ * I.card) (u : z ∈ I) (A : Op S.Space) :
    ‖osc S.sites z (flow S.sampler t A)‖ ≤
      32*exp (growth C₀ * I.card - γ*t) * ‖A‖ := by
  obtain ⟨Y,f,q⟩ := expand r A
  conv_lhs => rw [f]
  simp only [map_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (sum_le_sum fun b _ => (osc_product h g p e u (Copy.single_norm a b) _).trans
      (mul_le_mul_of_nonneg_left (q a b) (by positivity)))).trans_eq
  simp only [sum_const,card_univ,card_bits,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have k : (2:ℝ)^I.card = exp (I.card*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [k,growth,show (3*log 2+2*C₀)*I.card-γ*t =
    I.card*log 2 + (I.card*log 2 + (I.card*log 2 + 2*(C₀*I.card)-γ*t)) by ring,
    exp_add _ (_+(_-_)),exp_add _ (_-_)]
  ring
end Magnets.Islands
