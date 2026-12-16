import Gibbs.Assembly.Route

/-! # The concrete three-register exchange meets the entropy criterion -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Assembly
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs SwapPath
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}
variable {Z : Op (Block H)} {A₀ : H.sites → Op (Block H)} {r₀ N : ℕ}
  {s₀ : ℝ} {V : Op (Block H × (Stack.spare d).V H.sites)} {τ : State ((Stack.spare d).V H.sites)}

lemma first (l : Layers H K) (v : Direct.Frame (origin d) V (reference H) τ C c)
    (j : Cascade.Cutoff d N n C c) :
    Controlled K (l.flip V) n (Cascade.cost N n) :=
  ⟨(Cascade.cost_positive _ _).le,Cascade.control l v j,l.fixes v⟩

def size (d p q N n : ℕ) := amplitudes (Stack.width d) (d+1) p q (Cascade.cost N n)
def factor (N n : ℕ) := loss (Cascade.cost N n) (Cascade.gain N n)

lemma size_nonneg (d p q N n : ℕ) : 0 ≤ size d p q N n :=
  amplitudes_pos _ _ _ _ (Cascade.cost_positive _ _).le

lemma factor_nonneg (N n : ℕ) : 0 ≤ factor N n :=
  loss_nonneg (Cascade.cost_positive _ _).le (Cascade.positive _ _).le

theorem gate (l : Layers H K) (v : Direct.Frame (origin d) V (reference H) τ C c)
    (j : Cascade.Cutoff d N n C c) (y : 2*Stack.width d ≤ N) (k : Enough (d+1) p q n) :
    Nonempty (Idle.Gate K (Active H) p q (size d p q N n) (factor N n) (factor N n) (π/2)) := by
  obtain ⟨f,t⟩ := circuit (matching l) univ
  have h := first l v j
  have r := propagated h t y j.one (π/2)
  exact ⟨l.copy.incl,_,r.unit,route h k (l.involutive v.unit) t y j.one,
    r.locality k r.unit,terminal t v.unit r.unit⟩

end Gibbs.Assembly
