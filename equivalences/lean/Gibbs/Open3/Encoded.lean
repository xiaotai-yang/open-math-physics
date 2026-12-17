import Gibbs.Open3.Calibration

/-! # A sufficient pair of exact matrix identities -/
noncomputable section
open Finset Real Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
open Bath Slab
variable {d T n : ℕ} {Λ E C : Region d} {S U : Slab d}
  {α B M N Q : ℝ} {e : Economy d} {w : ℂ}

variable {c : Scales d} {P F X Y : Region d} {Z : Code Λ}
  {A I J G : Sensor Λ} {H : Bath Λ} {x : Site d}

namespace Slab
variable {r : ℕ} {A₀ A₁ A₂ A₃ : Sensor U.sites} {a₁ a₂ a₃ : ℂ}

open Open3.Tube
variable {M₀ M₁ : Sensor S.sites} {D : ℂ → ℂ → Sensor S.sites}
   {β : ℂ} {H₀ : Bath S.sites}

variable {P₀ : Paths d} {S₀ : Sample d} {f : ℂ → ℂ}

def normalizer (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (D : ℂ → ℂ → Sensor S.sites) (f : ℂ → ℂ) (z : ℂ) :=
  f (z/S.m) * S.originSum P n c D (z/S.m)

def front (F : Region d) (β : ℂ) := Complex.exp (-β * F.card)

lemma front_norm (F : Region d) (β : ℂ) :
    ‖front F β‖ = exp (-β.re * F.card) := by
  simp [front,Complex.norm_exp,Complex.mul_re]

structure Encoded (S : Slab d) (C : Region d) (n : ℕ) (c : Scales d)
    (D : ℂ → ℂ → Sensor S.sites) (f : ℂ → ℂ) (P₀ : Paths d) (S₀ : Sample d) : Prop where
  samples : Transverse S₀ P₀.edges
  tests : MatrixTests S c D
  nonzero : ∀ w : ℂ, ‖w‖ < 1 → f w ≠ 0
  diff : ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ f w
  ordinary : ∀ z : ℂ, ‖z‖ ≤ 5 → ∀ β : ℂ, ‖β‖ ≤ 3*c.e.K →
    P₀.Z S₀ c.t S.m z β = f (z/S.m) * (front (S.side S.edges) β *
      (S.lineField (S.family C) n c (z/S.m) β).sum (D (z/S.m) β))
  special : P₀.Z S₀ c.t S.m turn c.e.K = f (turn/S.m) *
      (S.reverseField (S.family C) n c (turn/S.m)).sum (D (turn/S.m) c.e.K)

namespace Encoded
variable (a : Encoded S C n c D f P₀ S₀) (v : Instance c.e c.α S n C)
include a v

lemma holo : DifferentiableOn ℂ (S.normalizer (S.family C) n c D f) (Metric.ball 0 5) := by
  intro z i
  have h := scaled (v.beam a.tests).high (mem_ball_zero_iff.mp i).le
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_comp' (g := fun w => f w * S.originSum (S.family C) n c D w)
    (f := fun w : ℂ => w/S.m)
  · exact (a.diff _ h).mul (a.tests.origin_diff h)
  fun_prop

lemma valid : ∀ z ∈ Metric.ball (0:ℂ) 5, S.normalizer (S.family C) n c D f z ≠ 0 := by
  intro z i
  have h := scaled (v.beam a.tests).high (mem_ball_zero_iff.mp i).le
  exact mul_ne_zero (a.nonzero _ h) (v.origin_ne a.tests h)

lemma reading : Reading S S.edges c.e c.α (S.reference (S.family C) n c) (fun w => D w 0)
    (P₀.normalized S₀ c.t S.m (S.normalizer (S.family C) n c D f)) := by
  constructor
  · intro z j β k
    have i := scaled (v.beam a.tests).high j
    refine ⟨_,_,v.line_ready a.tests i k,a.tests.edit i k,?_,line_priced k,?_,?_⟩
    · intro x p
      by_cases u : x ∈ S.side S.edges
      · exact mem_union_right _ u
      exact mem_union_left _ (mem_sdiff.mpr ⟨p,u⟩)
    · rw [Paths.normalized,a.ordinary _ j _ k,normalizer,mul_div_mul_left _ _ (a.nonzero _ i),
        norm_div,norm_mul,front_norm]
      rfl
    intro u r
    subst z
    rw [zero_div]
    exact line_real (a.tests.ready 0 (by simp) β k) (a.tests.real β k r) r
  have i := scaled (v.beam a.tests).high turn_le
  refine ⟨_,_,v.reverse_ready a.tests i,a.tests.reverse i,Subset.refl _,
    fun x _ => S.price_le _ _ x,?_⟩
  rw [Paths.normalized,a.special,normalizer,mul_div_mul_left _ _ (a.nonzero _ i),norm_div,
    score,exp_zero,one_mul]
  rfl

theorem compare (b : Beats c.e c.α S C (max 1 Q)) :
    ∃ (L A Γ : ℝ) (Φ : ℂ → ℂ), Q*S.m*L < A ∧
      Comparison S₀ P₀ c.t S.m c.e.K L A growth Γ Φ := by
  have p := v.beam a.tests
  have y := p.beats b
  exact ⟨_,_,_,_,y.2,p.comparison a.samples (a.holo v) (a.valid v) (a.reading v) y.1⟩

end Encoded
end Slab
end Gibbs.Open3
