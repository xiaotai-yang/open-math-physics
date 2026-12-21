import JointAreaLaws.Physical

/-!
# Manuscript statements in β, J and physical time

This file is a second entry point for readers who want to compare the
quantifiers and exponents directly with `join-area-laws-revised-lean.tex`.
A local Hamiltonian has strength at most J. The state at inverse temperature
β is `(H.atBeta hβ).σ`. Real time is t. The buffer B is the complement of
the union of the two disjoint outer regions.

The model and output encoding are specified in Model.lean and BitModel.lean.
The OTOC and two-point formulas, including the machine input, are written
out in Physical.lean. All logarithms below are natural.
-/
noncomputable section
namespace JointAreaLaws.Manuscript
open Gibbs CkgGap Real Matrix Bits Box.Local
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Theorem 1. The state ρ is arbitrary. -/
theorem theorem1 (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ,0 < C ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
      ∀ (Λ : Box D d) (H : Λ.Local R J) (A : Λ.Region) (ρ : State Λ.Config),
        Λ.mi ρ A ≤ ρ.entropy (H.atBeta hβ).σ +
          C*Λ.boundary A * min (β*J) (√(β*J)) := by
  obtain ⟨C,hC,h⟩ := mutual_information D d R hR
  exact ⟨C,hC,fun β J hβ hJ Λ H => h _ (mul_pos hβ hJ) Λ (H.atBeta hβ)⟩

/-- Theorem 2. The conclusion holds also for a lower bound on the separation. -/
theorem theorem2 (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ M c : ℝ,0 < M ∧ 0 < c ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
    ∀ (Λ : Box D d) (H : Λ.Local R J) (A C : Λ.Region) (r : ℕ),Disjoint A C →
      (∀ x ∈ A,∀ y ∈ C,r ≤ Λ.distance x y) → ∀ ρ : State Λ.Config,
        Λ.cmi ρ A C ≤ ρ.entropy (H.atBeta hβ).σ +
          M*Λ.boundary A * √(1+β*J) * (β*J/(1+β*J))^⌈c*r⌉₊ := by
  obtain ⟨M,c,hM,hc,h⟩ := conditional_separation D d R hR
  exact ⟨M,c,hM,hc,fun β J hβ hJ Λ H => h _ (mul_pos hβ hJ) Λ (H.atBeta hβ)⟩

/-- Theorem 3, in the stronger simultaneous form of the second draft.
The box and Hamiltonian are chosen before the queried distance r. -/
theorem theorem3 :
    ∃ (d R : ℕ) (c C p l u b₀ : ℝ),
    0 < d ∧ 0 < R ∧ 0 < c ∧ 0 < C ∧ 0 < p ∧ 0 < l ∧ 0 < u ∧ 0 < b₀ ∧
    ∀ β J : ℝ,∀ hβ : 0 < β,0 < J → b₀ ≤ β*J →
    (∃ (Λ : Box 1 d) (H : Λ.Local R J) (A : Λ.Region),Λ.boundary A = 1 ∧
      c*√(β*J)/(log (2+β*J))^(3/2:ℝ) ≤ Λ.mi (H.atBeta hβ).σ A) ∧
    ∀ rMax : ℕ,1 ≤ rMax → ∃ (Λ : Box 2 d) (H : Λ.Local 1 J) (A : Λ.Region),
      Λ.Square A ∧ l*√(β*J) ≤ Λ.boundary A ∧ (Λ.boundary A:ℝ) ≤ u*√(β*J) ∧
      ∀ r : ℕ,1 ≤ r → r ≤ rMax → ∃ Z : Λ.Region,
        (∀ y,y ∈ Z ↔ ∀ x ∈ A,r ≤ Λ.distance x y) ∧ Λ.Gap A Z r ∧
        c*Λ.boundary A*√(β*J)/(log (2+β*J))^p * exp (-C*r/(β*J)) ≤
          Λ.cmi (H.atBeta hβ).σ A Z := by
  obtain ⟨d,R,c,C,p,l,u,b₀,hd,hR,hc,hC,hp,hl,hu,hb,h⟩ := simultaneous_lower_bounds
  refine ⟨d,R,c,C,p,l,u,b₀,hd,hR,hc,hC,hp,hl,hu,hb,?_⟩
  intro β J hβ _ hi
  obtain ⟨⟨Λ,H,A,he,h₁⟩,h₂⟩ := h _ hi
  obtain ⟨G,hG,_⟩ := H.physical hβ
  refine ⟨⟨Λ,G,A,he,h₁.trans_eq (Box.mi_congr hG _).symm⟩,?_⟩
  intro rMax hm
  obtain ⟨L,E,Q,sq,lo,hi',hs⟩ := h₂ rMax hm
  obtain ⟨F,hF,_⟩ := E.physical hβ
  refine ⟨L,F,Q,sq,lo,hi',?_⟩
  intro r hr hx
  obtain ⟨Z,hZ,gap,hcmi⟩ := hs r hr hx
  exact ⟨Z,hZ,gap,hcmi.trans_eq (Box.cmi_congr hF _ _).symm⟩

/-- Proposition 1. -/
theorem proposition1 (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K : ℝ,0 < K ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
      ∀ (Λ : Box D d) (H : Λ.Local R J) (A : Λ.Region) (x : ℝ),0 < x → x ≤ 1 →
      log (projective (1/x) (Λ.across A ((H.atBeta hβ).power x))) ≤
        K*Λ.boundary A*min (β*J*x) (√(β*J*x)) := by
  obtain ⟨K,hK,h⟩ := thermal_log D d R hR
  exact ⟨K,hK,fun β J hβ hJ Λ H => h _ (mul_pos hβ hJ) Λ (H.atBeta hβ)⟩

/-- Proposition 2. The variable t here is the imaginary part of the power. -/
theorem proposition2 (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ L C : ℝ,0 < L ∧ 0 < C ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
    ∀ (Λ : Box D d) (H : Λ.Local R J) (A Z : Λ.Region) (r : ℕ),
      Λ.Gap A Z r → R < r → ∀ t : ℝ,
      log (Box.ordered A Z (cp (H.atBeta hβ).σ (t*Complex.I))) ≤
        L*Λ.boundary A * pathSeries R r (C*(β*J)*|t|) := by
  obtain ⟨L,C,hL,hC,h⟩ := real_time_locality D d R hR
  exact ⟨L,C,hL,hC,fun β J hβ hJ Λ H => h _ (mul_pos hβ hJ) Λ (H.atBeta hβ)⟩

/-- Corollary 1. -/
theorem corollary1 (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ,0 < C ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
    ∀ (Λ : Box D d) (H : Λ.Local R J) (A : Λ.Region),
      reflected (Λ.onCut A (H.atBeta hβ).σ) =
        2*log (projective 2 (Λ.across A (H.atBeta hβ).root)) ∧
      reflected (Λ.onCut A (H.atBeta hβ).σ) ≤
        C*Λ.boundary A * min (β*J) (√(β*J)) := by
  obtain ⟨C,hC,h⟩ := reflected_entropy D d R hR
  exact ⟨C,hC,fun β J hβ hJ Λ H => h _ (mul_pos hβ hJ) Λ (H.atBeta hβ)⟩

/-- Corollary 2. The binary precision offset, hidden constant and machine
are fixed before the input. The log Z convention sets the empty term to zero. -/
theorem corollary2 (d R : ℕ) (hR : 1 ≤ R) :
    ∃ (P : Machine) (a : ℕ) (K : ℝ),0 < K ∧
    ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
    ∀ (Λ : Box 1 d) (H : Λ.Local R J) (ε : ℝ),0 < ε → ε < 1 →
    ∀ w,(H.atBeta hβ).Input (precision a Λ.length (β*J) 0 ε) (accuracy ε) w →
    ∃ (T : Train Λ) (z : ℚ) (n : ℕ),
      let x := log (Λ.length/ε)
      let u := K*(1+(√(β*J) + √x + (β*J*x)^(1/3:ℝ)))
      let Φ := Train.contract T.zeroIndex T.mps
      let σ := Train.contract (T.zeroIndex,T.zeroIndex) T.mpo
      P.Runs w (T.bits ++ rat z) n ∧ BitBudget Λ.length n u ∧
      log T.bond ≤ u ∧ log (Fintype.card (Fin T.bond × Fin T.bond)) ≤ u ∧
      matHsNorm Φ = 1 ∧ matHsNorm (Φ-(H.atBeta hβ).root) ≤ ε/2 ∧
      σ.PosSemidef ∧ σ.trace = 1 ∧ trNorm (σ-(H.atBeta hβ).σ.mat) ≤ ε ∧
      |(z:ℝ)-log (H.atBeta hβ).E.Z| ≤ ε := by
  obtain ⟨P,a,K,hK,h⟩ := Input.full_heat d R hR
  exact ⟨P,a,K,hK,fun β J hβ hJ Λ H => h _ (mul_pos hβ hJ) Λ (H.atBeta hβ)⟩

/-- Corollary 3. See Physical.Run for the input, two trains and both traces.
Both assertions include all 0 < ε < 1. -/
theorem corollary3 (d R k : ℕ) (hR : 1 ≤ R) :
    (∀ c : ℝ,0 < c → Physical.Run d R k (fun β t => |t| ≤ c*β)
      (fun β J _ x => 1+(√(β*J) + √x + (β*J*x)^(1/3:ℝ)))) ∧
    Physical.Run d R k (fun _ _ => True)
      (fun β J t x => √(1+β*J) + J*|t|/√(1+β*J) + x) := by
  obtain ⟨hf,hl⟩ := Input.full_correlators d R k hR
  exact ⟨fun c hc => Physical.transfer (hf c hc)
    (fun _ _ hβ h => (bounded_time hβ _ _).mpr h) (fun _ _ _ _ _ => rfl),
    Physical.transfer hl (fun _ _ _ _ => trivial)
      (fun _ _ _ _ hβ => by rw [physical_scale hβ])⟩

/-- Corollary 4. An arbitrary region can have more than one cut edge. -/
theorem corollary4 (d R k : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ,0 < C ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
    ∀ (Λ : Box 1 d) (H : Λ.Local R J) (A : Λ.Region) (P : Op Λ.Config),
      Λ.Probe k P → ∀ t : ℝ,
      let X := Λ.across A (Physical.inserted H hβ t P)
      let u := √(1+β*J) + J*|t|/√(1+β*J)
      log (schmidtSum X) ≤ C*Λ.boundary A*u ∧
      ∀ ε : ℝ,0 < ε → ε < 1 →
        log (approxRank X ε) ≤ C*(Λ.boundary A*u + log (1/ε)) := by
  obtain ⟨C,hC,h⟩ := dynamical_schmidt d R k hR
  refine ⟨C,hC,?_⟩
  intro β J hβ hJ Λ H A P hp t
  have ht := h _ (mul_pos hβ hJ) Λ (H.atBeta hβ) A P hp (t/β)
  dsimp only at ht
  rw [Physical.word_eq,physical_scale hβ] at ht
  exact ht

end JointAreaLaws.Manuscript
