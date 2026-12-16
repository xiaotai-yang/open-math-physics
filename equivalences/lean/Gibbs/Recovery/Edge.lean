import Gibbs.Recovery.Marginal

/-! # Trace tests on one edge of the strip -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {ρ : State μ} {σ : State κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {L : Energy κ}
  {V : Op (κ × α)} {X Y : Col μ α}

def edge (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (L : Energy κ)
    (V : Op (κ × α)) (X Y : Col μ α) :=
  ∑ j, ∑ i, ρ.mean (f (L.slide (-(1/2)) (blockMap j i V)) * ((X i)ᴴ * Y j))

lemma edge_pair (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (L : Energy κ) (V : Op (κ × α))
    (U : Op μ) (Z : Col κ α) (Y : Col μ α) :
    edge ρ f L V (left α U (fun i => f (Z i))) Y =
      pair ρ (normalize f L (blocks V (prepare L Z))) (left α Uᴴ Y) := by
  rw [edge,pair_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [normalize, ← embed_star, conjTranspose_mul, Energy.power_star,
    conjTranspose_conjTranspose, blocks,prepare,Finset.mul_sum,map_sum,Finset.sum_mul]
  rw [show ρ.mean = ρ.meanMap from rfl, map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Energy.slide,neg_neg,map_mul,left_apply,conjTranspose_mul,embed_star,
    Matrix.mul_assoc]

variable (ρ f L V)

def inSecond (X : Col μ α) : Probe (Col μ α) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => edge ρ f L V X Y
    map_add' := by
      intro Y Z
      simp only [edge,Pi.add_apply,Matrix.mul_add,State.mean_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c Y
      simp only [edge,Pi.smul_apply,Matrix.mul_smul,State.mean_smul,← Finset.mul_sum]
      rfl }

def inFirst (Y : Col μ α) : Probe (Col μ α) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => star (edge ρ f L V X Y)
    map_add' := by
      intro X Z
      simp only [edge,Pi.add_apply,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
        State.mean_add,Finset.sum_add_distrib,star_add]
    map_smul' := by
      intro c X
      simp only [edge,Pi.smul_apply,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
        State.mean_smul,← Finset.mul_sum,StarMul.star_mul,star_star]
      change _ = c * _
      rw [mul_comm] }

variable {ρ f L V}
namespace Reduction
variable [DecidableEq α] (p : Reduction ρ f σ L) (h : ‖V‖ ≤ 1)
include p h

lemma mixed (a : X ∈ Inside α f) {U} (k : ‖U‖ ≤ 1) (y : SmallCol Y) :
    ‖edge ρ f L V (left α U X) Y‖ ≤ 1 := by
  obtain ⟨Z,z,b⟩ := a
  rw [funext b, edge_pair]
  have d : ‖Uᴴ‖ ≤ 1 := (norm_star U).le.trans k
  exact pair_bound ρ (p.column_bound h z) (small_pair ρ (y.left_mul d))

lemma first_test (y : SmallCol Y) : inFirst ρ f L V Y ∈ Tests α f := by
  intro X a U k
  change ‖star (edge ρ f L V (left α U X) Y)‖ ≤ 1
  rw [norm_star]
  exact p.mixed h a k y

lemma second_test [Nonempty μ] (a : X ∈ Inside α f) :
    inSecond ρ f L V X ∈ Tests α f := by
  intro Y b U k
  have z := p.mixed h a (show ‖(1:Op μ)‖ ≤ 1 from norm_one.le) ((inside_small b).left_mul k)
  rw [show left α (1:Op μ) X = X from funext fun i => by rw [left_apply,one_mul]] at z
  exact z

end Reduction
end Recovery
end Gibbs
