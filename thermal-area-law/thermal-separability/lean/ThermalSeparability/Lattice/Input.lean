import ThermalSeparability.Lattice.VolumeDecay

/-! A single pair of constants for both choices of end and both
information estimates. The area input comes from JointAreaLaws. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator

variable {D d R r : ℕ} {Λ : Box D d} {b : ℝ} {A C : Λ.Region}

def size (Λ : Box D d) (A C : Λ.Region) (b : ℝ) :=
  min (min (A.card:ℝ) C.card) ((area Λ A C : ℝ)*√b)

theorem size_nonneg (Λ : Box D d) (A C : Λ.Region) (b : ℝ) : 0 ≤ size Λ A C b := by
  unfold size
  positivity

def Inputs (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ) (K c : ℝ) :=
  Λ.cmi H.σ A C ≤ K * size Λ A C b * exp (-c*r/b) ∧
    min (Λ.mi H.σ A) (Λ.mi H.σ C) ≤ K * size Λ A C b

theorem boundary_min {x K y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y)
    (hA : x ≤ K*Λ.boundary A*y) (hC : x ≤ K*Λ.boundary C*y) :
    x ≤ (K*(3:ℝ)^D)*area Λ A C*y := by
  have h (Z : Λ.Region) :
      (Λ.boundary Z : ℝ) ≤ (inner Λ Z).card * (3:ℝ)^D := by
    exact_mod_cast edges_le_inner Λ Z
  unfold area
  rcases le_total (inner Λ A).card (inner Λ C).card with h'|h'
  · rw [min_eq_left h']
    exact hA.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h A) hK) hy).trans_eq (by ring))
  · rw [min_eq_right h']
    exact hC.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h C) hK) hy).trans_eq (by ring))

theorem fuse {x P Q K c C₁ C₂ : ℝ} (hb : 1 ≤ b)
    (hp : 0 ≤ P) (hP : P ≤ K) (hQ : Q ≤ K)
    (h₁ : c ≤ C₁) (h₂ : c ≤ C₂)
    (hv : x ≤ P * min (A.card:ℝ) C.card * exp (-C₁*r/b))
    (ha : x ≤ Q * area Λ A C * √b * exp (-C₂*r/b)) :
    x ≤ K * size Λ A C b * exp (-c*r/b) := by
  have hb' := zero_le_one.trans hb
  have hK := hp.trans hP
  unfold size
  rcases le_total (min (A.card:ℝ) C.card) ((area Λ A C:ℝ)*√b) with h|h
  · rw [min_eq_left h]
    apply hv.trans
    gcongr
  · rw [min_eq_right h,← mul_assoc K]
    apply ha.trans
    gcongr

theorem lattice_inputs (D d R : ℕ) (hr : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ), Disjoint A C → Λ.Gap A C r →
      Inputs Λ H A C r K c := by
  obtain ⟨M,hm,hmi⟩ := equilibrium_mi mutual_information D d R hr
  obtain ⟨Q,c,hq,hc,hcmi⟩ := equilibrium_cmi conditional_mutual_information D d R hr
  obtain ⟨P,t,hp,ht,hvol⟩ := volume_decay D d R hr
  let K := max (max P (Q*3^D)) (max (2*log d) (M*3^D))
  have h₁ : P ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : Q*3^D ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : 2*log d ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : M*3^D ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK := hp.trans_le h₁
  refine ⟨K,min t c,hK,lt_min ht hc,?_⟩
  intro b hb Λ H A C r dis gap
  have hb' := zero_lt_one.trans_le hb
  have ha := hcmi b hb Λ H A C r dis gap
  have hg := hcmi b hb Λ H C A r dis.symm (gap_flip gap)
  rw [cmi_swap] at hg
  have hv := hvol b hb Λ H A C r dis gap
  have hw := hvol b hb Λ H C A r dis.symm (gap_flip gap)
  rw [cmi_swap] at hw
  constructor
  · refine fuse hb hp.le h₁ h₂ (min_le_left _ _) (min_le_right _ _) ?_ ?_
    · rcases le_total (A.card:ℝ) C.card with he|he
      · rwa [min_eq_left he]
      · rwa [min_eq_right he]
    rw [mul_assoc _ (√b)]
    rw [mul_assoc _ (√b)] at ha hg
    exact boundary_min hq.le (by positivity) ha hg
  · have hleft := hmi b hb Λ H A
    have hright := hmi b hb Λ H C
    have ha' := boundary_min hm.le (sqrt_nonneg b)
      ((min_le_left _ (Λ.mi H.σ C)).trans hleft)
      ((min_le_right (Λ.mi H.σ A) _).trans hright)
    have hlog : 0 ≤ 2*log d := mul_nonneg (by norm_num) (log_natCast_nonneg _)
    have hov : min (Λ.mi H.σ A) (Λ.mi H.σ C) ≤ 2*log d * min (A.card:ℝ) C.card := by
      rw [mul_min_of_nonneg _ _ hlog]
      exact min_le_min (mi_volume _ _) (mi_volume _ _)
    unfold size
    rw [mul_min_of_nonneg _ _ hK.le,← mul_assoc K]
    exact le_min (hov.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)))
      (ha'.trans (by gcongr))

end ThermalSeparability
