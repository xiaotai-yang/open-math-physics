import JointAreaLaws.Train.Gibbs

/-! Simultaneous tensor approximation for the two regularized correlators, at the two different time scales. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {d R k : ℕ} {Λ : Box 1 d} {b s c ε B : ℝ} (H : Λ.Local R b)
  {V W : Op Λ.Config}

def Estimates (s ε B : ℝ) (V W : Op Λ.Config) :=
  ∃ X Y : Train Λ,
    log X.bond ≤ B ∧ log Y.bond ≤ B ∧
    matHsNorm (X.amplitude - H.staticWord V) ≤ ε/64 ∧
    matHsNorm (Y.amplitude - H.probeWord s W) ≤ ε/64 ∧
    ‖trace ((V*Y.amplitude)^2) - H.otoc s V W‖ ≤ ε/8 ∧
    ‖trace (X.amplitude*Y.amplitude) - H.twoPoint s V W‖ ≤ ε/8 ∧
    (∃ p, grid p X ∧ p ≤ needed d B (accuracyScale Λ.length ε)) ∧
    (∃ p, grid p Y ∧ p ≤ needed d B (accuracyScale Λ.length ε))

theorem estimate_of_fits {B' : ℝ} (hB : B' ≤ B) (he : Tolerance Λ.length ε)
    (hV : Λ.Probe k V) (hW : Λ.Probe k W)
    (hx : Fits (H.probeWord 0 V) ε B') (hy : Fits (H.probeWord s W) ε B) :
    Estimates H s ε B V W := by
  rw [static] at hx
  obtain ⟨X,hu,hp,hx⟩ := hx
  obtain ⟨Y,hv,hq,hy⟩ := hy
  have h₁ := he.1
  have h₂ := he.2.1
  have ha := H.correlate s V W X.amplitude Y.amplitude hV.1 hW.1
    (by positivity : 0 < ε/8) (by linarith) (by linarith) (by linarith)
  refine ⟨X,Y,hu.trans hB,hv,hx,hy,ha.1,ha.2,⟨_,hp,?_⟩,⟨_,hq,le_rfl⟩⟩
  unfold needed
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (log_nonneg (by norm_num)))

theorem bounded (hr : 1 ≤ R) (hb : 0 < b) (he : Tolerance Λ.length ε)
    (hV : Λ.Probe k V) (hW : Λ.Probe k W) (hs : |s| ≤ c) :
    Estimates H s ε (sharpConstant d R k c * fastScale b (accuracyScale Λ.length ε)) V W :=
  estimate_of_fits H le_rfl he hV hW (fast H hr hb he hV (by rw [abs_zero];exact (abs_nonneg s).trans hs))
    (fast H hr hb he hW hs)

theorem unrestricted (hr : 1 ≤ R) (hb : 0 < b) (he : Tolerance Λ.length ε)
    (hV : Λ.Probe k V) (hW : Λ.Probe k W) (s : ℝ) :
    Estimates H s ε (longConstant d R k * (timeScale b s + accuracyScale Λ.length ε)) V W := by
  have hh : timeScale b 0 ≤ timeScale b s := by
    simp only [timeScale,abs_zero,mul_zero,zero_div,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  exact estimate_of_fits H (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (long_pos d R k).le) he hV hW
    (arbitrary_time H hr hb he hV 0) (arbitrary_time H hr hb he hW s)

def CorrelatorTensors : Prop :=
  ∀ d R k : ℕ,1 ≤ R → ∀ c : ℝ,0 < c → ∃ K L : ℝ,0 < K ∧ 0 < L ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε s : ℝ), Tolerance Λ.length ε →
      ∀ V W : Op Λ.Config,Λ.Probe k V → Λ.Probe k W →
      (|s| ≤ c → Estimates H s ε (K*fastScale b (accuracyScale Λ.length ε)) V W) ∧
      Estimates H s ε (L*(timeScale b s + accuracyScale Λ.length ε)) V W

theorem correlator_tensors : CorrelatorTensors := by
  intro d R k hr c _
  refine ⟨sharpConstant d R k c,longConstant d R k,sharp_pos _ _ _ _,long_pos _ _ _,?_⟩
  intro b hb Λ H ε s he V W hV hW
  exact ⟨bounded H hr hb he hV hW,unrestricted H hr hb he hV hW s⟩


end JointAreaLaws.Trains
