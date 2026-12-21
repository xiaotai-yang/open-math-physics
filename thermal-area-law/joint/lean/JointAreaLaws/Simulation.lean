import JointAreaLaws.BitModel
import JointAreaLaws.SimulationError

/-!
Bit-level simulation targets. The rational MPS, its exact normalization
convention, and the double layer specify both outputs with a single string.
A correlator run supplies approximating trains as well as the estimates, so
the dimension refers to actual tensors. The regimes share the same probes.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix CkgGap Real Bits Box.Local
open scoped ComplexOrder

def fastScale (b x : ℝ) := √b + √x + (b*x) ^ (1/3 : ℝ)
def accuracyScale (n : ℕ) (ε : ℝ) := log (n/ε)

/-- A finite-size big-O convention. The cutoff n/ε ≥ 2 avoids asking for
zero bits of overhead when n = 1 and ε tends to one. -/
def Tolerance (n : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ε < 1 ∧ 2 ≤ n/ε

def BitBudget (n t : ℕ) (u : ℝ) : Prop := (t : ℝ) ≤ n * exp u

def GibbsSimulation : Prop :=
  ∀ d R : ℕ, 1 ≤ R → ∃ (M : Machine) (a : ℕ) (K : ℝ), 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε : ℝ),
      Tolerance Λ.length ε →
      ∀ w, H.Input (precision a Λ.length b 0 ε) (accuracy ε) w →
      ∃ (T : Train Λ) (z : ℚ) (t : ℕ),
        let u := K * fastScale b (accuracyScale Λ.length ε)
        M.Runs w (T.bits ++ rat z) t ∧ BitBudget Λ.length t u ∧
        log T.bond ≤ u ∧ log (T.bond^2 : ℕ) ≤ u ∧
        matHsNorm T.normalized = 1 ∧ matHsNorm (T.normalized - H.root) ≤ ε/2 ∧
        T.density.PosSemidef ∧ T.density.trace = 1 ∧ trNorm (T.density - H.σ.mat) ≤ ε ∧
        |(z : ℝ) - log H.E.Z| ≤ ε

def CorrelatorRun (d R k : ℕ) (allowed : ℝ → Prop) (cost : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (M : Machine) (a : ℕ) (K : ℝ), 0 < K ∧
    ∀ b : ℝ, 0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε s : ℝ),
      Tolerance Λ.length ε → allowed s →
      let p := precision a Λ.length b (b*s) ε
      ∀ (V W : Op Λ.Config) (w v₁ v₂ : Word), H.Input p (accuracy ε) w →
      ProbeInput k p V v₁ → ProbeInput k p W v₂ →
      ∃ (X Y : Train Λ) (f g : Gaussian) (t : ℕ),
        let u := K * cost b s (accuracyScale Λ.length ε)
        M.Runs (w ++ fixed p (b*s) ++ v₁ ++ v₂)
          (X.bits ++ Y.bits ++ gaussian f ++ gaussian g) t ∧
        BitBudget Λ.length t u ∧ log X.bond ≤ u ∧ log Y.bond ≤ u ∧
        matHsNorm (X.amplitude - H.staticWord V) ≤ ε ∧
        matHsNorm (Y.amplitude - H.probeWord s W) ≤ ε ∧
        ‖value f - H.otoc s V W‖ ≤ ε ∧ ‖value g - H.twoPoint s V W‖ ≤ ε

def CorrelatorSimulation : Prop :=
  ∀ d R k : ℕ, 1 ≤ R →
    (∀ c : ℝ, 0 < c → CorrelatorRun d R k (fun s => |s| ≤ c)
      (fun b _ x => fastScale b x)) ∧
    CorrelatorRun d R k (fun _ => True) (fun b s x => timeScale b s + x)

theorem Train.normalized_hs {d : ℕ} {Λ : Box 1 d} (T : Train Λ) (h : T.amplitude ≠ 0) :
    matHsNorm T.normalized = 1 := by
  have hp : matHsNorm T.amplitude ≠ 0 := by
    rw [← schattenNorm_two]
    exact mt (schattenNorm_eq_zero_iff (by norm_num : (0:ℝ)<2) _).mp h
  rw [Train.normalized, hs_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (matHsNorm_nonneg _), inv_mul_cancel₀ hp]

theorem Train.output {d R : ℕ} {b : ℝ} {Λ : Box 1 d} (H : Λ.Local R b)
    (T : Train Λ) {u ε : ℝ} (h : T.amplitude ≠ 0) (hu : log T.bond ≤ u)
    (he : matHsNorm (T.normalized - H.root) ≤ ε/2) :
    log (T.bond^2 : ℕ) ≤ 2*u ∧ matHsNorm T.normalized = 1 ∧
    T.density.PosSemidef ∧ T.density.trace = 1 ∧ trNorm (T.density - H.σ.mat) ≤ ε := by
  refine ⟨?_,T.normalized_hs h,purification_to_gibbs H.σ _ (T.normalized_hs h) he⟩
  rw [Nat.cast_pow, log_pow]
  norm_num
  linarith

end JointAreaLaws
