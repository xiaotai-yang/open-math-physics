import Gibbs.Assembly.Tests

/-! # Transport each skew summand separately -/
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

def amplitudes (m d p q : ℕ) (a : ℝ) := SwapPath.price m (Skew.demand d p q) * a

lemma amplitudes_pos (m d p q : ℕ) (h : 0 ≤ a) : 0 ≤ amplitudes m d p q a :=
  mul_nonneg (SwapPath.price_pos _ _).le h

def fields (B : Network H m) (u : Z ∈ unitary _) (i : H.sites) :=
  Triple.turn u (kick (B.gate i))

lemma directions (h : Controlled H Z n a) (k : Enough d p q n) (B : Network H m) :
    Turn.Directions H p q (amplitudes m d p q a) (fields B h.unit) := by
  have s := h.turn k.jump h.unit
  refine ⟨amplitudes_pos _ _ _ _ h.nonneg,?_,?_,?_⟩
  · intro i
    rw [fields,←embed_star,skew (projection (B.unit i) (B.herm i)),map_neg]
  · intro i
    exact s.kills (kills (B.fixed i))
  intro i
  exact s.localize (direction B _ i)

def evolve (Z : Op (Block H)) (g : ℝ → Op (Block H)) := fun t => Z * g t * Z

lemma evolve_deriv (u : Z ∈ unitary _) (r : Circuit B univ g) (s : ℝ) :
    HasDerivAt (evolve Z g) ((∑ i, fields B u i) * evolve Z g s) s := by
  have j : (∑ i, fields B u i) = Triple.turn u (velocity B univ) := by
    rw [velocity,map_sum]
    rfl
  have i : Zᴴ * Z = 1 := u.1
  unfold evolve
  rw [j,Triple.turn_apply,Rotation.act,Matrix.mul_assoc,
    ← Matrix.mul_assoc Zᴴ,←Matrix.mul_assoc Zᴴ,i,one_mul]
  have t := ((r.deriv s).const_mul Z).mul_const Z
  simp only [Matrix.mul_assoc] at t ⊢
  exact t

end Gibbs.Assembly
