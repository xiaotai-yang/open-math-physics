import Gibbs.Idle.Columns

/-! # From single-site tests to the entire idle marginal -/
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
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}

lemma blocks {M : Op μ} {T : Op (μ × κ)}
    (g : ∀ a b, ∀ r : Ket μ, M * (blockMap a b T * r) = blockMap a b T * r) :
    leftOp μ κ M * T = T := by
  apply block_ext
  intro a b
  rw [left_test,block_left]
  ext i j : 1
  have h := g a b (Matrix.single j () 1)
  rw [←Matrix.mul_assoc] at h
  simpa only [Matrix.mul_single_apply_same,mul_one] using
    congrArg (fun Y : Ket μ => Y i ()) h

lemma whole (i : I ⊆ K.sites) (l : ∀ z : K.sites, z.val ∉ I → Free K z)
    (b : All K I R) {P : Op (Block K)} (f : P * (reference K).mat = (reference K).mat)
    (u : ∀ A, Commute P (Lift.row (localOp i A))) :
    leftOp (Block K) κ P * R.mat = R.mat := by
  apply blocks
  intro a c r
  have e (z : K.sites) (g : z.val ∉ I) :
      test z * (blockMap a c R.mat * r) = blockMap a c R.mat * r := by
    have m := b z g
    rw [Pass,left_test] at m
    rw [←Matrix.mul_assoc,←block_left,m]
  obtain ⟨A,k⟩ := column i l e
  rw [k,←Matrix.mul_assoc,(u A).eq,Matrix.mul_assoc,vector f]

lemma support (w : Copy H K φ) (b : All K (H.sites.map φ) R) :
    leftOp (Block K) κ (sites sdiff_subset (bell (rest H K φ)).mat) * R.mat = R.mat := by
  refine whole w.incl (fun _ g => w.free g) b
    (captured (pure_purification _) (idle w)) ?_
  intro A
  have t := Purity.separate (sdiff_subset : rest H K φ ⊆ K.sites)
    w.incl sdiff_disjoint (bell (rest H K φ)).mat (A ⊗ₖ (1:Op (Bits (H.sites.map φ))))
  rw [sites,sites,Alignment.both,tensor_test,map_one] at t
  exact t


end Gibbs.Idle
