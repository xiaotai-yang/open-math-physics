import Magnets.Core.Coefficient

/-! # The four-spin construction meets all hypotheses on the full square -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Remote Tiny ArrayModel
open scoped Kronecker
namespace Core
variable {F₀ F₁ : Site d → Embed Λ Four} {i j₀ : Λ}
  {a₁ : Op Four} {A₀ : Op Eight} {δ m : ℝ}


def limit := 7 + ‖first‖ + ‖second‖

lemma large : 7 ≤ limit := by unfold limit;linarith [norm_nonneg first,norm_nonneg second]

variable [Nonempty Λ]
namespace Prepared
variable (g₀ : Prepared c X F₀)
include g₀

lemma effective (i : e ∈ axial Q) :
    let t := pair (atCore F₀ coreP) e
    let V := jointOf F₀ first e
    let W := jointOf F₀ second e
    t * ((1/4:ℂ) • (V * V * V) - (1/2:ℂ) • (W*V + V*W)) * t =
      t * pinsTerm c e * t := by
  dsimp only
  refine Eq.trans ?_ (g₀.compressed i)
  rw [pair_eq (g₀.bond i),joint_eq (g₀.bond i),joint_eq (g₀.bond i)]
  simpa only [map_mul,map_sub,map_add,map_smul] using congrArg (g₀.bond i).joint splitting

theorem system : System c X (atCore F₀ coreD) (atCore F₀ coreP)
    (jointOf F₀ first) (jointOf F₀ second) (pinsTerm c) limit := by
  have l := large
  refine ⟨by linarith,g₀.pins,g₀.sub,fun x i => (g₀.reg _ i).localize _,
    fun x i => (g₀.reg _ i).real p_plain,g₀.penalties,
    fun x _ => (embed_norm (F₀ x) coreD).trans (core_cap.trans (by linarith)),
    fun _ _ => core_gap.embed _,fun _ _ => ?_,
    g₀.insertion moves_first ?_,g₀.insertion moves_second ?_,
    fun _ i _ t => g₀.raise moves_first i t,fun _ i => g₀.square i,
    fun _ i => g₀.effective i,fun _ h => pins_self h _,
    fun _ _ => (pins_norm _ _).trans l,fun _ h => pins_local h _⟩
  · rw [atCore,atCore,←map_mul,kill,map_zero]
  · unfold limit;linarith [norm_nonneg second]
  unfold limit;linarith [norm_nonneg first]

end Prepared

lemma value (c : Cells Λ Q) (k : a^2*δ^3 = 4*K/3) :
    result Q (pinsTerm c) δ a =
      ((4*(K:ℂ)/3)*((axial Q).card*(-45/8:ℂ))) • (1:Op (Bits Λ)) + model c K := by
  have h : (↑(a^2):ℂ) * (δ:ℂ)^3 = 4*(K:ℂ)/3 := by exact_mod_cast k
  rw [result,h,model]
  simp only [pinsTerm,sum_sub_distrib,←Finset.smul_sum,smul_sub,sum_const,
    ←Nat.cast_smul_eq_nsmul ℂ]
  module

end Core
end Chiral
end Magnets
