import Gibbs.Recovery.Levels

/-!
# The reduced state of a canonical purification

A square matrix R represents the vector with coefficients R i j.
Channels that keep just one factor of the second register are written in
terms of a column. Its isometry law gives trace one, including for a
nontrivial first register.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery
variable {e : Op ι →⋆ₐ[ℂ] Op μ} {X : Col μ α} {U : Op μ}

def IsometryCol (X : Col μ α) : Prop := ∑ i, (X i)ᴴ * X i = 1

lemma IsometryCol.small [Nonempty μ] (h : IsometryCol X) : SmallCol X := by
  rw [SmallCol,h,norm_one]

lemma IsometryCol.embedded {Z : Col ι α} (h : IsometryCol Z)
    (e : Op ι →⋆ₐ[ℂ] Op μ) : IsometryCol (fun i => e (Z i)) := by
  unfold IsometryCol at h
  simp only [IsometryCol,← embed_star,← map_mul,← map_sum,h,map_one]

def reduced (R : Op μ) (X : Col μ α) : Op (μ × α) :=
  let T := column (fun i => R*(X i)ᴴ)
  T*Tᴴ

omit [DecidableEq μ] in
lemma reduced_pos (R : Op μ) (X : Col μ α) :
    (reduced R X).PosSemidef := posSemidef_self_mul_conjTranspose _

lemma reduced_trace {R : Op μ} (r : R.IsHermitian) (h : IsometryCol X) :
    trace (reduced R X) = trace (R*R) := by
  rw [reduced]
  rw [trace_mul_comm, column_product, trace_sum]
  have a (i : α) : trace ((R*(X i)ᴴ)ᴴ * (R*(X i)ᴴ)) =
      trace ((X i)ᴴ * X i * (R*R)) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,r.eq,← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  simp only [a]
  rw [← trace_sum,← Finset.sum_mul,h,one_mul]

omit [DecidableEq μ] in
lemma reduced_block {R : Op μ} (r : R.IsHermitian) (X : Col μ α) (i j : α) :
    blockMap i j (reduced R X) = R * ((X i)ᴴ * X j) * R := by
  have e : blockMap i j (reduced R X) = (R*(X i)ᴴ) * (R*(X j)ᴴ)ᴴ := rfl
  rw [e,conjTranspose_mul,r.eq,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

omit [DecidableEq μ] in
lemma trace_blocks (A B : Op (μ × α)) :
    trace (A*B) = ∑ j, ∑ i, trace (blockMap i j A * blockMap j i B) := by
  have e : trace (A*B) = ∑ i, trace (blockMap i i (A*B)) := by
    rw [Matrix.trace,Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [e, Finset.sum_comm (f := fun j i => trace (blockMap i j A * blockMap j i B))]
  simp only [block_product,trace_sum]

omit [DecidableEq μ] in
lemma reduced_expect {R : Op μ} (r : R.IsHermitian) (X : Col μ α) (V : Op (μ × α)) :
    trace (reduced R X * V) =
      ∑ j, ∑ i, trace (R * blockMap j i V * R * ((X i)ᴴ * X j)) := by
  rw [trace_blocks]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [reduced_block r, Matrix.mul_assoc _ R,trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq μ] in
lemma trace_real {A B : Op μ} (a : A.IsHermitian) (b : B.IsHermitian) :
    star (trace (A*B)) = trace (A*B) := by
  rw [← trace_conjTranspose,conjTranspose_mul,a.eq,b.eq,trace_mul_comm]

variable [DecidableEq α]

lemma density_bound {A : Op μ} (a : A.PosSemidef) (t : trace A = 1) (V : Op μ) :
    ‖trace (A*V)‖ ≤ ‖V‖ := by
  simpa only [State.mean,State.ofMatrix_mat] using (State.ofMatrix A a t).mean_bound V

lemma reduced_bound {R : Op μ} (r : R.IsHermitian) (s : trace (R*R) = 1)
    (h : IsometryCol X) (V : Op (μ × α)) : ‖trace (reduced R X * V)‖ ≤ ‖V‖ :=
  density_bound (reduced_pos _ _) ((reduced_trace r h).trans s) _

end Recovery
end Gibbs
