import ThermalSeparability.Canonical.Regime

/-!
# Canonical comparison with the entire mirror

For large distances and for a small end the general time-zero estimate
suffices. In the remaining regime the width reduction and the time-domain
argument give a polynomial in the smaller boundary. The trace cap
converts this to its square root with a uniform change of decay rate.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace Canonical

theorem shift_length {r : ℕ} {b c : ℝ} (hr : 0 < r) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    exp (-c*((r-1:ℕ):ℝ)/b) ≤ exp c * exp (-c*r/b) := by
  have h := zero_lt_one.trans_le hb
  rw [Nat.cast_sub hr,Nat.cast_one,←exp_add,exp_le_exp]
  field_simp
  nlinarith

theorem width_le {a : ℕ} (ha : 1 ≤ a) (D T : ℕ) :
    1+(width D T a:ℝ) ≤ (1+prefactor D T)*(a:ℝ)^(2*D+1) := by
  rw [width,Nat.cast_mul,Nat.cast_pow,add_mul,one_mul]
  exact add_le_add (one_le_pow₀ (by exact_mod_cast ha)) le_rfl

theorem weaken_decay {K L a c d b t : ℝ} (hk : K ≤ L) (hl : 0 ≤ L)
    (_ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t) (hd : d ≤ c) :
    K*√a*exp (-c*t/b) ≤ L*√a*exp (-d*t/b) := by
  gcongr

end Canonical

theorem canonical_comparison : CanonicalLaw := by
  intro D d R hR
  by_cases hd : 1 ≤ d
  · obtain ⟨K,c,L,hK,hc,hL,hdir⟩ := direct_regimes D d R hR
    obtain ⟨B,hB,hent⟩ := strip_any D d R hR
    let κ := Canonical.exponent D d R L
    let M := Canonical.factor D d R B * (1+prefactor D D)*exp κ
    let m := 2*D+1
    have hκ : 0 < κ := Canonical.exponent_pos D R hd hL
    have hm : 1 ≤ m := by unfold m;omega
    have hv : (0:ℝ)<m := by exact_mod_cast hm
    refine ⟨max K (max 2 M),min c (κ/(2*m)),lt_max_of_lt_left hK,lt_min hc (by positivity),?_⟩
    intro b hb Λ H A G r dis gap
    have h := zero_lt_one.trans_le hb
    let a := area Λ A G
    have ha : 1 ≤ a := area_pos dis gap
    have hj : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
    refine le_min (kms_two _) ?_
    rcases le_total (L*log (2+b)) ((r:ℝ)/b) with hs|hs
    · exact ((hdir b hb Λ H A G r dis gap (.inr hs)).trans (min_le_right _ _)).trans
        (Canonical.weaken_decay (le_max_left _ _) (by positivity) hj h
          (Nat.cast_nonneg _) (min_le_left _ _))
    rcases geometry (T:=D) le_rfl dis gap with hstrip|⟨he,_⟩
    · obtain ⟨P⟩ := hstrip
      have hr := gap_pos dis gap
      have ht := (div_le_div_of_nonneg_right
        (show ((r-1:ℕ):ℝ) ≤ r by exact_mod_cast Nat.sub_le r 1) h.le).trans hs
      obtain ⟨x,hx,y,hy,_⟩ := gap.1
      have hg : Canonical.EntropyBound Λ H.σ (B*b) :=
        fun X Y l p Q hl => hent b hb Λ H X Y l p Q hl
      have u := Canonical.strip_rate P hR hb hL ht H ⟨x,hx⟩ ⟨y,hy⟩ dis hB hg
      have hp := (by linarith [Canonical.factor_two D R hd B] :
        0 < Canonical.factor D d R B)
      have g : kms (ends Λ H.σ dis) ≤ M*(a:ℝ)^m*exp (-κ*r/b) := by
        apply u.trans
        apply (mul_le_mul (mul_le_mul_of_nonneg_left (Canonical.width_le ha D D) hp.le)
          (Canonical.shift_length hr hb hκ.le) (exp_pos _).le (by positivity)).trans_eq
        unfold M m
        ring
      apply ((le_min (kms_two _) g).trans (cap_power hj hm b κ r)).trans
      exact Canonical.weaken_decay (le_max_right _ _) (by positivity) hj h
        (Nat.cast_nonneg _) (min_le_right _ _)
    · exact ((hdir b hb Λ H A G r dis gap (.inl he)).trans (min_le_right _ _)).trans
        (Canonical.weaken_decay (le_max_left _ _) (by positivity) hj h
          (Nat.cast_nonneg _) (min_le_left _ _))
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro _ _ Λ
    exact (hd Λ.size_pos).elim

theorem scalar_boundary (D d R : ℕ) (hr : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A G : Λ.Region) (r : ℕ) (dis : Disjoint A G), Λ.Gap A G r →
      ∀ M : Op (Λ.Basis A), ‖M‖ ≤ 1 →
        0 ≤ kmsLoss (ends Λ H.σ dis) M ∧
        kmsLoss (ends Λ H.σ dis) M ≤ min 2 (K*√(area Λ A G)*exp (-c*r/b)) := by
  obtain ⟨K,c,hK,hc,g⟩ := canonical_comparison D d R hr
  refine ⟨K,c,hK,hc,?_⟩
  intro b hb Λ H A G r dis gap M hm
  have hs := scalar_comparison (ρ := ends Λ H.σ dis) (faithful_relabel H.E.faithful _) M hm
  exact ⟨hs.1,hs.2.trans (g b hb Λ H A G r dis gap)⟩

end ThermalSeparability
