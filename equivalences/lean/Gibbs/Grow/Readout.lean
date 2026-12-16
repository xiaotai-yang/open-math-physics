import Gibbs.DecaySpace.Kernel
import Gibbs.Direction.Travel
import Gibbs.Smear.Uniform

/-! # Moments for the compressed failure observable -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

lemma localized (d p : ℕ) (j : 0 < C) (k : 0 < c) :
    ∃ b > 0, ∀ {H : Sample d} {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
      {U : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)},
      Direct.Frame w U (reference H) τ C c → ∀ {x : H.sites} {A : Op (Block H)},
        Readout w U τ x.val A → Tiny (Layout.data d) x.val p b A := by
  obtain ⟨m,l⟩ := Filter.eventually_atTop.1 (poly_profile d p j k zero_lt_one)
  let n := m+1
  have h : 1 ≤ n := by unfold n;omega
  refine ⟨(n:ℝ)^p,by positivity,?_⟩
  intro H G w U τ f x A s
  apply tiny h
  · exact mul_le_of_le_one_left (by positivity) (f.read s).2
  intro r t
  obtain ⟨B,y,_,e⟩ := f.near s x.property r
  refine ⟨B,y.up (hood_mono (by omega)) hood_sub,?_⟩
  refine (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (r:ℝ)^p)).trans ?_
  rw [profile,mul_right_comm]
  exact (l r (le_trans (Nat.le_succ _) t)).trans (one_le_pow₀ (Nat.one_le_cast.mpr h))

lemma kernel (f : Direct.Frame w U (reference H) τ C c)
    {A : Op (Block H)} (s : Readout w U τ x A) :
    A * (reference H).mat = 0 :=
  Direct.kills (f.read s).1 (pure_purification H.target) (f.read_zero s)


end Gibbs.Grow
