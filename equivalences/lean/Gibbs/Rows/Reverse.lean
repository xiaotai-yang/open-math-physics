import Gibbs.Rows.Square

/-! # Reversing one ordered pair of frequencies -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

lemma swap_piece (D : Energy μ) (p : P.IsHermitian) (i : μ × μ) :
    D.piece i.swap P = (D.piece i P)ᴴ := by
  apply D.toBasis_injective
  have k := D.toBasis_hermitian p
  have w : star (D.toBasis P i.1 i.2) = D.toBasis P i.2 i.1 := by
    rw [←Matrix.conjTranspose_apply,k.eq]
  rw [Energy.toBasis_star,Energy.piece,Energy.piece,Energy.to_from,Energy.to_from,
    Matrix.conjTranspose_single,w]
  rfl

lemma swap_freq (D : Energy μ) (i : μ × μ) : D.freq i.swap = -(D.freq i) := by
  rw [Energy.freq,Energy.freq,neg_sub]
  rfl

omit [DecidableEq μ] in
lemma reverse (V : (μ × μ) → (μ × μ) → Op μ) :
    (∑ i, ∑ j, V i j) = ∑ i : μ × μ, ∑ j : μ × μ, V j.swap i.swap := by
  let e := Equiv.prodComm μ μ
  rw [Finset.sum_comm]
  rw [←e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  exact (e.sum_comp _).symm

def modes (D : Energy μ) (P Y : Op μ) (i : μ × μ) :=
  residual (D.freq i) (D.piece i P) Y

def parent (D : Energy μ) (P Y : Op μ) := ∑ i, ∑ j,
  transformed (D.freq i) (D.freq j) (D.piece i P) (D.piece j P) Y

theorem parent_square (D : Energy μ) (p : P.IsHermitian) (Y : Op μ) :
    parent D P Y = ∑ i, ∑ j, kernelC (D.freq i) (D.freq j) •
      adj (D.freq i) (D.piece i P) (modes D P Y j) := by
  simp only [modes,expand,sum_add_distrib]
  rw [reverse (fun i j => second (D.freq i) (D.freq j) (D.piece i P) (D.piece j P) Y)]
  simp only [swap_freq,swap_piece D p,←sum_add_distrib,assemble]
  rfl

theorem trace_parent (D : Energy μ) (p : P.IsHermitian) (Y : Op μ) :
    (pairing Y (parent D P Y)).re = cost D.freq (modes D P Y) := by
  rw [parent_square D p,cost_eval,pairing]
  simp only [Finset.mul_sum,trace_sum,Complex.re_sum,Matrix.mul_smul,trace_smul,smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [kernelC,real_part,modes,modes,adjoint]
  rfl

end Rows
end Gibbs
