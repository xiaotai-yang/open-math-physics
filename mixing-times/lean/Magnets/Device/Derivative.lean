import Magnets.Device.Reach
import Magnets.Dress.Tangent

/-! # Uniform tangent estimates for bounded pieces of a layer -/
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

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}

open Dress

def envelope (m : ℝ) (n : ℕ) := (1+m)^n-1

lemma envelope_mono (m : 0 ≤ b) (h : r ≤ s) : envelope b r ≤ envelope b s :=
  sub_le_sub (pow_le_pow_right₀ (by linarith : 1 ≤ 1+b) h) le_rfl

lemma envelope_nn (m : 0 ≤ b) (r : ℕ) : 0 ≤ envelope b r := by
  simpa [envelope] using envelope_mono m (Nat.zero_le r)

lemma envelope_add (b : ℝ) (r s : ℕ) :
    envelope b r + envelope b s + envelope b r * envelope b s = envelope b (r+s) := by
  simp only [envelope,pow_add];ring

lemma Layer.tangent (p : Layer S D₀ v₀)
    (g : ∀ i ∈ S, Tangent (v₀ i) (A₀ i) ε b) (o : 0 ≤ ε) :
    Tangent p.gate (∑ i ∈ S, A₀ i) ε (envelope b S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Layer.gate,noncommProd_empty,sum_empty,card_empty,envelope,pow_zero,sub_self]
    exact Tangent.one _
  | @insert i S m ih =>
    have u : S ⊆ insert i S := subset_insert _ _
    have v := (g i (mem_insert_self i S)).mul (ih (p.sub u) (fun _ h => g _ (u h))) o
    have e : b + envelope b S.card + b * envelope b S.card = envelope b (S.card+1) := by
      rw [envelope,envelope,pow_succ];ring
    rw [e] at v
    rw [Layer.gate,noncommProd_insert_of_notMem _ _ _ _ m,sum_insert m,card_insert_of_notMem m]
    exact v

lemma pulse_support (p : Supported X A) (sk : Aᴴ = -A) (δ : ℝ) :
    Supported X (pulse A sk δ).val := by
  intro i h
  exact ⟨((p.scale δ) i h).1.exp_left,((p.scale δ) i h).2.exp_left⟩

end Chiral
end Magnets
