import ThermalSeparability.Columns.Transfer
import ThermalSeparability.Signed.Dual

/-! Retaining only the labels of an operator column. The environment
contains the final physical system and the initial purifying copy. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

def pack (M : Matrix (I × X) X ℂ) : Matrix I (X × X) ℂ :=
  Matrix.of fun i j => M (i,j.1) j.2

def packet (ρ : State X) (F : I → Op X) := pack (amp ρ F)
def record (ρ : State X) (F : I → Op X) := gram (packet ρ F)
def memory (ρ : State X) (F : I → Op X) := ∑ i, F i * ρ.mat * (F i)ᴴ

omit [DecidableEq I] [DecidableEq X] in
theorem pack_hs (M : Matrix (I × X) X ℂ) : matHsNorm (pack M) = matHsNorm M := by
  simp only [matHsNorm,matHsNormSq_eq_sum,Fintype.sum_prod_type,pack,of_apply]

omit [DecidableEq I] in
theorem packet_hs (ρ : State X) (F : I → Op X) : matHsNorm (packet ρ F) = size ρ F :=
  pack_hs _

omit [DecidableEq I] [Fintype I] in
theorem packet_sub (ρ : State X) (F G : I → Op X) :
    packet ρ (F-G) = packet ρ F - packet ρ G := by rw [packet,amp_sub];rfl

omit [DecidableEq I] in
theorem packet_dist (ρ : State X) (F G : I → Op X) :
    matHsNorm (packet ρ F - packet ρ G) = size ρ (F-G) := by rw [←packet_sub,packet_hs]

omit [DecidableEq X] [DecidableEq I] [Fintype I] in
theorem pack_cross (A B : I → Op X) (i j : I) :
    (pack (col A) * (pack (col B))ᴴ) i j = trace (A i * (B j)ᴴ) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,pack,col,conjTranspose_apply,of_apply,
    Matrix.trace,diag_apply]

omit [DecidableEq I] [Fintype I] in
theorem packet_cross (ρ : State X) (F G : I → Op X) (i j : I) :
    (packet ρ F * (packet ρ G)ᴴ) i j = trace (F i * ρ.mat * (G j)ᴴ) := by
  rw [packet,packet,amp,amp,← col_mul,← col_mul,pack_cross,conjTranspose_mul,root_star,
    ← Matrix.mul_assoc,Matrix.mul_assoc (F i),root_sq]

omit [DecidableEq I] [Fintype I] in
theorem record_entry (ρ : State X) (F : I → Op X) (i j : I) :
    record ρ F i j = ρ.mean ((F j)ᴴ * F i) := by
  rw [record,gram,packet_cross,trace_mul_cycle,trace_mul_comm,State.mean]

omit [DecidableEq I] in
theorem memory_eq (ρ : State X) (F : I → Op X) :
    memory ρ F = matPtrace1 (gram (amp ρ F)) := by
  have e : gram (amp ρ F) = col F * ρ.mat * (col F)ᴴ := by
    rw [amp,gram,conjTranspose_mul,root_star,← Matrix.mul_assoc,
      Matrix.mul_assoc (col F),root_sq]
  rw [e]
  ext i j : 1
  simp only [memory,matPtrace1,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,col,of_apply]

theorem Iso.memory_near (h : Iso F) (g : Iso G) (ρ : State X) :
    trNorm (memory ρ F - memory ρ G) ≤ 2*size ρ (F-G) := by
  rw [memory_eq,memory_eq,←ptr_sub]
  have hp (M : Matrix (I × X) X ℂ) : (gram M).IsHermitian :=
    (posSemidef_mul_conjTranspose_self _).1
  apply (ptr_trace_bound ((hp _).sub (hp _))).trans
  unfold size
  simpa only [amp_sub,show matHsNorm (amp ρ F) = 1 from h.size_eq _,
    show matHsNorm (amp ρ G) = 1 from g.size_eq _,one_add_one_eq_two] using
    (show trNorm (gram (amp ρ F)-gram (amp ρ G)) ≤ _ from gram_error _ _)

def labelState (ρ : State X) (h : Iso F) :=
  vectorState (packet ρ F) ((packet_hs ρ F).trans (h.size_eq _))

theorem label_mat (ρ : State X) (h : Iso F) : (labelState ρ h).mat = record ρ F := vector_mat _ _

theorem Iso.near (h : Iso F) (g : Iso G) (ρ : State X) :
    dist₁ (labelState ρ h) (labelState ρ g) ≤ 2*size ρ (F-G) := by
  rw [dist₁,label_mat,label_mat]
  apply (gram_error _ _).trans
  rw [packet_hs,packet_hs,h.size_eq,g.size_eq,packet_dist,one_add_one_eq_two]

omit [DecidableEq I] in
theorem flip_size (ρ : State X) (F G : I → Op X) : size ρ (F-G) = size ρ (G-F) := by
  rw [size,size,amp_sub,amp_sub,hs_flip]

omit [DecidableEq I] in
theorem triangle (ρ : State X) (F G K : I → Op X) :
    size ρ (F-K) ≤ size ρ (F-G)+size ρ (G-K) := by
  rw [size,size,size,amp_sub,amp_sub,amp_sub]
  exact hs_triangle _ _ _

end ThermalSeparability.Columns
