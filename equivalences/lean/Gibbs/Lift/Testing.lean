import Gibbs.Lift.Cyclic

/-! # Testing identities on the cyclic family -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

variable [Nonempty μ]

lemma ext (h : ∀ X Y, trace ((ket D X)ᴴ * (M*ket D Y)) =
    trace ((ket D X)ᴴ * (N*ket D Y))) : M = N := by
  ext i j : 1
  obtain ⟨X,e⟩ := onto D (Matrix.single i () 1)
  obtain ⟨Y,f⟩ := onto D (Matrix.single j () 1)
  have k := h X Y
  simpa only [e,f,conjTranspose_single,star_one,trace_single_mul,one_smul,
    Matrix.mul_single_apply_same,mul_one] using k

lemma linear (h : ∀ X, M*ket D X = N*ket D X) : M = N := by
  exact ext (D:=D) fun _ Y => by rw [h Y]

lemma add (D : Energy μ) (X Y : Op μ) : ket D (X+Y) = ket D X + ket D Y := by
  rw [ket,Matrix.add_mul];rfl

lemma sub (D : Energy μ) (X Y : Op μ) : ket D (X-Y) = ket D X - ket D Y := by
  rw [ket,Matrix.sub_mul];rfl

lemma neg (D : Energy μ) (X : Op μ) : ket D (-X) = -ket D X := by
  rw [ket,Matrix.neg_mul];rfl

lemma zero (D : Energy μ) : ket D 0 = 0 := by
  rw [ket,Matrix.zero_mul];rfl

lemma sum (D : Energy μ) (V : ι → Op μ) :
    ket D (∑ i, V i) = ∑ i, ket D (V i) := by
  rw [ket,Matrix.sum_mul]
  ext ⟨a,b⟩ k : 1
  simp only [vec,ket,of_apply,Matrix.sum_apply]

end Gibbs.Lift
