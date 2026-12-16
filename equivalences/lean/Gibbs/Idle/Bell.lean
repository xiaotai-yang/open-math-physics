import Gibbs.Idle.Symmetry

/-! # The doubled-site Bell test is twirling on Gibbs vectors -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}

def pin (C : Op μ) := (2:ℂ)⁻¹ • (1 + both C)

omit [Fintype μ] in
lemma pin_herm (p : C.IsHermitian) : (pin C).IsHermitian := by
  have b : (both C).IsHermitian := by
    rw [both,IsHermitian,conjTranspose_kronecker,p.eq,p.transpose.eq]
  exact (isHermitian_one.add b).smul (by rw [IsSelfAdjoint,star_inv₀,star_ofNat])

lemma pin_ket [Nonempty μ] (g : Commute D.mat C) (w : C ∈ unitary _) (X : Op μ) :
    pin C * Lift.ket D X = Lift.ket D (pinch C X) := by
  rw [pin,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,both_ket g w,pinch_apply,←Lift.add]
  rw [Lift.ket,Lift.ket,Matrix.smul_mul]
  rfl

def test (x : Λ) := pin (onsite Λ (x,2)) * pin (onsite Λ (x,0))

def Free (K : Sample n) (z : K.sites) :=
  ∀ j, Commute K.energy.mat (onsite K.sites (z,j))

lemma project (h : Free K z) (X : Op K.Space) :
    test z * Lift.ket K.energy X = Lift.ket K.energy (twirl z X) := by
  rw [test,Matrix.mul_assoc,pin_ket (h 0) (onsite_unitary _ _),
    pin_ket (h 2) (onsite_unitary _ _)]
  rfl

theorem projection (h : Free K z) : Projection (test z) := by
  constructor
  · rw [test,IsHermitian,conjTranspose_mul,(pin_herm (onsite_hermitian _ _)).eq,
      (pin_herm (onsite_hermitian _ _)).eq]
    apply Lift.linear (D:=K.energy)
    intro X
    simp only [Matrix.mul_assoc,pin_ket (h _) (onsite_unitary _ _)]
    have w := commute_pinches (Or.inr (onsite_anti z))
    exact congrArg (Lift.ket K.energy) (DFunLike.congr_fun w.symm.eq X)
  apply Lift.linear (D:=K.energy)
  intro X
  rw [Matrix.mul_assoc,project h,project h,(twirl_central z X).fixed]


end Gibbs.Idle
