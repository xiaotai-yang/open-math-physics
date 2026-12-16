import Gibbs.Tables.Model

/-!
# Uniform dynamical implications, with actual on-site CKG dynamics

The family argument is always explicit. A theorem for F can be specialized to
localize F. Passing in the opposite direction requires a separate proof.
-/
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {F G : Family d}

def MLSI (F : Family d) := ∃ α : ℝ, 0 < α ∧
  ∀ S ∈ F, MLSIAt S.sampler S.target α

def CompleteMLSI (F : Family d) := ∃ α : ℝ, 0 < α ∧
  ∀ S ∈ F, CompleteAt S.sampler S.target α

def Rapid (F : Family d) := ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
  ∀ S ∈ F, RapidAt S.sampler S.target S.size A B

def Gap (F : Family d) := ∃ γ : ℝ, 0 < γ ∧
  ∀ S ∈ F, GapAt S.sampler S.target γ

def Stable (F : Family d) := ∀ R : ℕ, ∃ δ : ℝ, 0 < δ ∧ MLSI (perturb F R δ)

theorem CompleteMLSI.ordinary (h : CompleteMLSI F) : MLSI F := by
  obtain ⟨α,ha,m⟩ := h
  exact ⟨α,ha,fun S u => (m S u).toMLSI⟩

lemma Bounds.energy {R : ℕ} {J : ℝ} (b : Bounds F R J) {S : Sample d} (hs : S ∈ F) :
    ‖S.energy.mat‖ ≤ J * S.size := by
  rw [Sample.energy_mat]
  exact (b.incident S hs).norm_total

theorem MLSI.rapid (m : MLSI F) (h : Regular F) : Rapid F := by
  obtain ⟨α,ha,k⟩ := m
  obtain ⟨R,J,b⟩ := h
  refine ⟨overhead (1+2*J) α, 2/α, overhead_pos (by linarith [b.nonneg]) ha,
    by positivity, ?_⟩
  intro S hs
  exact qubit_mixing S.energy S.card_space b.nonneg (b.energy hs) ha (k S hs)

theorem Rapid.gap (r : Rapid F) : Gap F := by
  obtain ⟨A,B,_,hb,k⟩ := r
  exact ⟨B⁻¹,inv_pos.mpr hb,fun S hs => (k S hs).toGap hb⟩

theorem MLSI.gap (m : MLSI F) : Gap F := by
  obtain ⟨α,ha,k⟩ := m
  exact ⟨α/2,by positivity,fun S hs => mlsi_gap S.energy ha (k S hs)⟩

theorem CompleteMLSI.rapid (m : CompleteMLSI F) (h : Regular F) : Rapid F :=
  m.ordinary.rapid h

theorem CompleteMLSI.gap (m : CompleteMLSI F) : Gap F := m.ordinary.gap

lemma MLSI.weaken (m : MLSI F) (u : G ⊆ F) : MLSI G := by
  obtain ⟨α,ha,k⟩ := m
  exact ⟨α,ha,fun S h => k S (u h)⟩

lemma CompleteMLSI.weaken (m : CompleteMLSI F) (u : G ⊆ F) : CompleteMLSI G := by
  obtain ⟨α,ha,k⟩ := m
  exact ⟨α,ha,fun S h => k S (u h)⟩

lemma Rapid.weaken (m : Rapid F) (u : G ⊆ F) : Rapid G := by
  obtain ⟨A,B,ha,hb,k⟩ := m
  exact ⟨A,B,ha,hb,fun S h => k S (u h)⟩

lemma Gap.weaken (m : Gap F) (u : G ⊆ F) : Gap G := by
  obtain ⟨γ,hg,k⟩ := m
  exact ⟨γ,hg,fun S h => k S (u h)⟩

/-- The rate constants remain common over all the open restrictions. -/
theorem local_dynamical_chain (h : Regular F) :
    (CompleteMLSI (localize F) → MLSI (localize F)) ∧
    (MLSI (localize F) → Rapid (localize F)) ∧
    (Rapid (localize F) → Gap (localize F)) :=
  ⟨CompleteMLSI.ordinary, fun m => m.rapid h.localize, Rapid.gap⟩

end Gibbs
