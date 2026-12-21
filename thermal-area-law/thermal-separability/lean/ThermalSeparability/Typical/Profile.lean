import ThermalSeparability.Typical.Variance

/-! Typicality and its converse in a form stable under arbitrary
physical and mirror relabelings, uniformly over all projections. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

variable {m : ℕ} {s δ ε : ℝ}

def Quiet (ρ : State A) (k ε : ℝ) :=
  ∀ E : Op A, Projection E → E.trace.re ≤ exp k → (ρ.mean E).re ≤ ε^2

def Profile (ρ : State A) (m : ℕ) (s δ ε : ℝ) :=
  (∃ E, Window ρ (m*(s-δ)) (m*(s+δ)) (ε^2) E) ∧ Quiet ρ (m*(s-2*δ)) ε

theorem quiet_of_window (h : Window ρ (m*(s-δ)) (m*(s+δ)) (ε^2/2) X)
    (e : exp (-(m:ℝ)*δ) ≤ ε^2/2) : Profile ρ m s δ ε := by
  refine ⟨⟨X,h.mono (by linarith [sq_nonneg ε])⟩,fun E he hk => ?_⟩
  have b := h.low_mass he hk
  rw [show (m:ℝ)*(s-2*δ) - m*(s-δ) = -(m:ℝ)*δ by ring] at b
  linarith

theorem miss_relabel (ρ : State A) (e : B ≃ A) (a b : ℝ) :
    miss (ρ.relabel e) a b = miss ρ a b :=
  e.sum_comp (fun i => ρ.p i * (1 - band a b (ρ.p i)))

theorem eventually_small {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, exp (-(m:ℝ)*δ) ≤ η := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (-log η / δ))] with m hm
  rw [neg_mul,←le_log_iff_exp_le he]
  linarith [(div_le_iff₀ hd).mp hm]

def Ready (ρ : State A) (m : ℕ) (δ ε : ℝ) :=
  typicalMiss m δ ρ ≤ ε^2 / 2 ∧ exp (-(m:ℝ)*δ) ≤ ε^2/2

theorem eventually_ready (ρ : State A) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Ready ρ m δ ε :=
  (many_miss ρ hd (by positivity)).and (eventually_small hd (by positivity))

theorem Ready.apply (h : Ready ρ m δ ε) (σ : State B) (e : B ≃ (Fin m → A))
    (k : ((many m ρ).relabel e).mat = σ.mat) :
    Profile σ m (S ρ) δ ε := by
  have hv := window ((many m ρ).relabel e) (m*(S ρ-δ)) (m*(S ρ+δ))
  rw [miss_relabel] at hv
  exact quiet_of_window ((hv.mono h.1).congr k) h.2

end ThermalSeparability.Typical
