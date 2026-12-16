import Gibbs.Assembly.Directions

/-! # The conjugated swap path on the host cube -/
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

def loss (a b : ℝ) := a*b*a

lemma loss_nonneg (x : 0 ≤ a) (y : 0 ≤ b) : 0 ≤ loss a b :=
  mul_nonneg (mul_nonneg x y) x

lemma propagated (h : Controlled H Z n a) (r : Circuit B univ g)
    (j : 2*m ≤ N) (i : 1 ≤ N) (t : ℝ) :
    Controlled H (evolve Z g t) n (loss a (Cascade.gain N n)) := by
  have b : Controlled H (g t) n (Cascade.gain N n) :=
    ⟨(Cascade.positive _ _).le,Cascade.strict (SwapPath.strict r t) j i n,SwapPath.commutes r t⟩
  exact (h.compose b).compose h

def route (h : Controlled H Z n a) (k : Enough d p q n) (z : Z*Z=1)
    (r : Circuit B univ g) (j : 2*m ≤ N) (i : 1 ≤ N) :
    Turn.Route H p q (amplitudes m d p q a) (loss a (Cascade.gain N n)) (π/2)
      (evolve Z g (π/2)) where
  V := fields B h.unit
  stages := evolve Z g
  duration := by positivity
  directions := directions h k B
  unit t := (propagated h r j i t).unit
  start := by rw [evolve,r.initial,Matrix.mul_one,z]
  finish := rfl
  derivative := evolve_deriv h.unit r
  localize t _ := (propagated h r j i t).preserves k _

end Gibbs.Assembly
