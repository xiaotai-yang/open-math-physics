import JointAreaLaws.Distill.Physical
import JointAreaLaws.Distill.Negativity

/-!
# Distillable entanglement across a thermal cut

The construction reuses the winding chain of Theorem 3(i). It gives
the earlier shuttle example's area and temperature dependence with a
smaller power of the logarithm. All qubits are physical spins and the
interaction range is at most 20. A single Hamiltonian at the indicated
temperature works for the entire trace-distance ball.

Spatial dimension is D+1. The transverse side lengths are wᵢ+1.
For a chain D = 0 and the empty product is one. The supremum ED uses
finite two-way local protocols with a fixed number of output Bell pairs.
See Distill/Rate.lean for the operational definition and Distill/Protocol.lean
for the admissible quantum operations.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Real Distill
open scoped ENNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

/-- Sharp temperature power of distillable entanglement across an
exact midpoint plane. The lower bounds hold also at trace distance 0.20.
The assertion Achieves includes a protocol for every
sufficiently large number of input copies and every positive tolerance. -/
theorem distillable_entanglement :
    ∃ c b₀ : ℝ, 0 < c ∧ 0 < b₀ ∧
    ∀ (D : ℕ) (w : Fin D → ℕ) (β J : ℝ) (hβ : 0 < β), 0 < J → b₀ ≤ β*J →
    ∃ (Λ : Box (D+1) 2) (H : Λ.Local 20 J) (A : Λ.Region),
      (∀ x, Λ.spin x = 1) ∧ (∀ i, Λ.side i.succ = w i) ∧
      (∃ l : ℕ, 0 < l ∧ 2*l = Λ.side 0+1 ∧ ∀ x, x ∈ A ↔ (x 0).val < l) ∧
      Λ.boundary A = (∏ i, (w i+1)) ∧
      ∀ ω : State Λ.Config, trNorm ((H.atBeta hβ).σ.mat - ω.mat)/2 ≤ 1/5 →
        let ρ := Λ.onCut A ω
        let R := c * Λ.boundary A * √(β*J) / (log (2+β*J))^(3/2:ℝ)
        Achieves ρ.mat R ∧ ENNReal.ofReal R ≤ ED ρ ∧ R ≤ EN ρ ∧
        ENNReal.ofReal (c * Λ.boundary A * √(β*J) / (log (2+β*J))^4) ≤ ED ρ := by
  refine ⟨1/100000000000000000000,Lower.Tape.threshold,by norm_num,Lower.Tape.threshold_pos,?_⟩
  intro D w β J hβ _ hb
  obtain ⟨Λ,H,A,⟨hs,hw,hm,ha⟩,cert⟩ := physical_supply w hβ hb
  refine ⟨Λ,H,A,hs,hw,hm,ha,?_⟩
  intro ω hω
  have h := cert.robust (Λ.onCut A ω) (by rw [onCut_distance];exact hω)
  dsimp only
  have eq : 1/100000000000000000000 * (Λ.boundary A:ℝ) * √(β*J) /
      (log (2+β*J))^(3/2:ℝ) = Λ.boundary A * lineRate (β*J) (1/100000000000000000000) := by
    unfold lineRate; ring
  rw [eq]
  exact ⟨h,le_ED h,h.le_EN,le_ED (h.weaken (logarithmic_loss (Nat.cast_nonneg _) (by norm_num) hb))⟩

/-- For every sufficiently large βJ and every prescribed positive
area a, a rectangular two-dimensional qubit box attains the rate. -/
theorem distillable_rectangle :
    ∃ c b₀ : ℝ, 0 < c ∧ 0 < b₀ ∧
    ∀ (a : ℕ), 1 ≤ a → ∀ (β J : ℝ) (hβ : 0 < β), 0 < J → b₀ ≤ β*J →
    ∃ (Λ : Box 2 2) (H : Λ.Local 20 J) (A : Λ.Region),
      Λ.boundary A = a ∧
      ENNReal.ofReal (c*a*√(β*J)/(log (2+β*J))^(3/2:ℝ)) ≤ ED (Λ.onCut A (H.atBeta hβ).σ) := by
  obtain ⟨c,b₀,hc,hb,ht⟩ := lower_bound
  refine ⟨c,b₀,hc,hb,?_⟩
  intro a ha β J hβ hJ h
  obtain ⟨Λ,H,A,⟨_,_,_,he⟩,_,hr,_⟩ := ht 1 (fun _ => a-1) β J hβ hJ h
  rw [Fin.prod_univ_one,Nat.sub_add_cancel ha] at he
  exact ⟨Λ,H,A,he,by rw [← he];exact hr⟩

/-- A one-dimensional witness across exactly one crossing edge. -/
theorem distillable_chain :
    ∃ c b₀ : ℝ, 0 < c ∧ 0 < b₀ ∧
    ∀ (β J : ℝ) (hβ : 0 < β), 0 < J → b₀ ≤ β*J →
    ∃ (Λ : Box 1 2) (H : Λ.Local 20 J) (A : Λ.Region),
      Λ.boundary A = 1 ∧
      ENNReal.ofReal (c*√(β*J)/(log (2+β*J))^(3/2:ℝ)) ≤ ED (Λ.onCut A (H.atBeta hβ).σ) := by
  obtain ⟨c,b₀,hc,hb,ht⟩ := lower_bound
  refine ⟨c,b₀,hc,hb,?_⟩
  intro β J hβ hJ h
  obtain ⟨Λ,H,A,⟨_,_,_,he⟩,_,hr,_⟩ := ht 0 (fun _ => 0) β J hβ hJ h
  simp only [Fintype.prod_empty] at he
  exact ⟨Λ,H,A,he,by simpa only [he,Nat.cast_one,mul_one] using hr⟩

/-- The upper bounds in the entanglement discussion after Corollary 1.
Both two-way distillation and logarithmic negativity obey the same
area law on arbitrary cuts of arbitrary finite rectangular boxes. -/
theorem entanglement_area_law (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β J : ℝ) (hβ : 0 < β), 0 < J →
    ∀ (Λ : Box D d) (H : Λ.Local R J) (A : Λ.Region),
      let ρ := Λ.onCut A (H.atBeta hβ).σ
      let cost := K * Λ.boundary A * min (β*J) (√(β*J))
      ED ρ ≤ ENNReal.ofReal (EN ρ) ∧ EN ρ ≤ reflected ρ ∧ reflected ρ ≤ cost ∧
      ED ρ ≤ ENNReal.ofReal cost ∧ EN ρ ≤ cost := by
  obtain ⟨K,hK,ht⟩ := reflected_entropy D d R hR
  refine ⟨K,hK,?_⟩
  intro β J hβ hJ Λ H A
  let ρ := Λ.onCut A (H.atBeta hβ).σ
  have h := (ht _ (mul_pos hβ hJ) Λ (H.atBeta hβ) A).2
  have he := (EN_le_reflected ρ).trans h
  exact ⟨ED_le_EN ρ,EN_le_reflected ρ,h,(ED_le_EN ρ).trans (ENNReal.ofReal_le_ofReal he),he⟩

end JointAreaLaws
