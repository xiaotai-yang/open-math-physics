import ThermalSeparability.Small.Shuffle

/-! The two ambient approximations in the scalar strip come from
the same localized real-time automorphism. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

def LocalMotion (ρ : State Λ.Config) (C G : Λ.Region) (T ξ : ℝ) :=
  ∀ t, |t| ≤ T → ∃ j : Op (Λ.Basis C) →⋆ₐ[ℂ] Op (Λ.Basis G),
    ∀ Q, ‖Q‖ ≤ 1 → ‖flowed ρ t (Λ.alg C Q) - Λ.alg G (j Q)‖ ≤ ξ*|t|

def samples (ρ : State Λ.Config) (Q : Op (Λ.Basis C)) (z : ℂ) :=
  pack g (wave ρ (Λ.alg C Q) z)

theorem start (hp : ρ.Faithful) (Q : Op (Λ.Basis C)) :
    samples g ρ Q 0 = vector ρ g * (fstOp _ _ Q)ᵀ := by
  rw [samples,wave,cp_full _ hp,one_mul,sub_zero,cp_half,local_eq g,pack_front,flat,packed]

theorem sample_path (hp : ρ.Faithful) (loc : LocalMotion ρ C G T ξ) :
    Path (vector ρ g) (samples g ρ) T ξ where
  norm := (pack_hs g (ρ.eval sqrt)).trans (root_hs _)
  diff Q i j := wave_entire hp (Λ.alg C Q) _ _
  bound Q hQ z a b := by
    rw [samples,pack_hs]
    exact wave_bound hp ((embed_norm _ _).trans hQ) a b
  physical t ht := by
    obtain ⟨j,hj⟩ := loc t ht
    refine ⟨(front g).comp j, fun Q hQ => ?_⟩
    change matHsNorm (samples g ρ Q _ - vector ρ g*(front g (j Q))ᵀ) ≤ _
    rw [samples,wave_left,←packed,←pack_front]
    change matHsNorm (pack g (flowed ρ t (Λ.alg C Q)*ρ.eval sqrt - Λ.alg G (j Q)*ρ.eval sqrt)) ≤ _
    rw [pack_hs,←Matrix.sub_mul]
    exact (op_left _ _).trans (hj _ hQ)
  mirror t ht := by
    obtain ⟨j,hj⟩ := loc t ht
    refine ⟨(back g).comp j, fun Q hQ => ?_⟩
    change matHsNorm (samples g ρ Q _ - vector ρ g*back g (j Q)) ≤ _
    rw [samples,wave_right,←packed,←pack_back]
    change matHsNorm (pack g (ρ.eval sqrt*flowed ρ t (Λ.alg C Q) - ρ.eval sqrt*Λ.alg G (j Q))) ≤ _
    rw [pack_hs,←Matrix.mul_sub]
    exact (op_right _ _).trans (hj _ hQ)

theorem local_estimate (hp : ρ.Faithful) (h : Disjoint A G) (loc : LocalMotion ρ C G T ξ)
    (ht : 1 ≤ T) (hL : 0 ≤ L) (hg : Analysis.guard T L ≤ 1)
    (hd : (Fintype.card (Λ.Basis A):ℝ)^2 ≤ exp L)
    (hk : (Fintype.card (Λ.Basis A):ℝ)^2*ξ ≤ exp (-2*T)) :
    Estimate (Λ.Basis A) (right (memory ρ h g)) (surcharge T L) :=
  estimate (sample_path g hp loc) (purifies _ _ _) (start g hp) ht hL hg hd hk

end ThermalSeparability.Small
