import ThermalSeparability.Signals.Zone

/-! Two estimates for the very same three-register marginal of the
canonical purification. They will be applied on opposite sides of
a single middle cut. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b ε : ℝ}
  {ρ : State Λ.Config}

open Strip
variable {q B K T : ℝ} {m : ℕ} (P : Strip Λ A C l p)

variable {H : Λ.Local R b} (w : Zone H m p q B T K)
include P w

theorem both (hl : 4*m ≤ l) (ha : A.Nonempty) (hc : C.Nonempty)
    {τ : State ((Λ.Basis A × Λ.Basis A) × Λ.Basis C)}
    (href : Reference H.σ (Λ.alg A) (Λ.alg C) τ) :
    PPTApprox τ (pptConstant*B*q) ∧ SignedTests τ (29*B*q) := by
  have hr := w.range
  have hm := w.space
  have hb := w.cold
  have h₀ : 0 < b := by linarith
  have h₁ : b ≤ m := by linarith [w.scaled]
  let S := P.front m
  let Z := (P.front (3*m))ᶜ
  have dis : Disjoint S Z := across P m
  have e : C ⊆ Z := P.end_outside (by omega)
  have e' : Disjoint (P.front (3*m)) C := disjoint_compl_right.mono_right e
  obtain ⟨r₁,g₁,u₁⟩ := gap_start P ha hc (by omega : m ≤ l)
  obtain ⟨r₂,g₂,u₂⟩ := Canonical.gap_end (i:=3*m) P ha hc
  have k₁ := w.resets _ _ _ (P.disjoint_end m).symm g₁ u₁ (P.back_edge (by omega))
  have k₂ := w.resets _ _ _ e' g₂ (by omega) (P.front_edge (by omega) (by omega))
  obtain ⟨L,hL⟩ := local_reset H.E.faithful (P.disjoint_end m).symm k₁
  obtain ⟨N,hN⟩ := local_reset H.E.faithful e' k₂
  rw [compl_compl] at hL
  have sep : L.separate N := hL.comm hN dis
  have co : L.commuting (Λ.alg C) := fun i _ => (hL i).comm ⟨_,rfl⟩ (dis.mono_right e)
  have hU : InRegion S L.twice := hL.lr hL
  constructor
  · have info := (outside_info P H.E.faithful hb h₁ hl w.info w.nonneg).trans w.loss
    exact L.ppt N (local_left _ _ hU) (local_right _ _ hN) info w.pos w.small w.large sep co href
  · apply L.signed N H.E.faithful w.pos w.small w.large w.time w.tail sep co href _ _
    · intro t ht
      obtain ⟨r,g,u⟩ := Canonical.gap_front (i:=m) (j:=3*m) P ha hc (by omega)
      have le : (m:ℝ)/R ≤ (r:ℝ)/R := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast (by omega : m ≤ r)
      have v := speed_pos D R Λ.size_pos
      have y : speed D d R*b*|t| ≤ (r:ℝ)/R :=
        (mul_le_mul_of_nonneg_left ht (by positivity)).trans (w.light.trans le)
      have z : reach D R*p*exp (-((r:ℝ)/R/2)) ≤ allowance q B :=
        le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (neg_le_neg (div_le_div_of_nonneg_right le (by norm_num))))
            (mul_nonneg (reach_pos _ _).le (Nat.cast_nonneg _))) w.distant
      have a := exchange H hr h₀ (gap_flip g) (by omega) dis (P.back_edge (by omega)) y
        hU hN N.localIso N.error z
      rwa [show 2*allowance q B = B*q^4 by unfold allowance;ring] at a
    · exact short (between P (i:=m) (j:=3*m) (by omega) (by omega)) H hr hb hm w.scaled
        w.info w.nonneg w.profile w.charge w.pos w.small hU hN

end ThermalSeparability.Signals
