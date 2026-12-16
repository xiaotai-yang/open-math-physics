import Gibbs.Rotation.Compression

/-! # The commuting algebra of vacuum events -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

def pass (v : Vacuum D) (Λ I : Region d) :=
  v.successOn (inter_subset_left : Λ ∩ I ⊆ Λ)

def miss (v : Vacuum D) (Λ I : Region d) := 1-pass v Λ I

lemma pass_at (v : Vacuum D) (i : I ⊆ Λ) : pass v Λ I = v.successOn i := by
  unfold pass
  congr 1
  exact inter_eq_right.mpr i

lemma miss_at (v : Vacuum D) (i : I ⊆ Λ) : miss v Λ I = v.failOn i := by
  rw [miss,pass_at v i]; rfl

lemma pass_proj (v : Vacuum D) (Λ I : Region d) : Projection (pass v Λ I) :=
  v.passes _

lemma miss_proj (v : Vacuum D) (Λ I : Region d) : Projection (miss v Λ I) :=
  (pass_proj v Λ I).other

lemma pass_empty (v : Vacuum D) (Λ : Region d) : pass v Λ ∅ = 1 := by
  obtain ⟨e⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (empty_size D)
  letI := e
  have a : (v.state ∅).mat = 1 := by
    ext i j : 1
    rw [Subsingleton.elim i (default : D.V ∅),Subsingleton.elim j (default : D.V ∅),
      one_apply,if_pos rfl]
    simpa only [Matrix.trace,diag_apply,Fintype.sum_unique] using (v.state ∅).trace_mat
  rw [pass_at v (empty_subset _),successOn,a,map_one]

lemma pass_split (v : Vacuum D) (Λ : Region d) (t : I ⊆ T) :
    pass v Λ T = pass v Λ I * pass v Λ (T \ I) := by
  unfold pass
  have a : Λ ∩ I ⊆ Λ ∩ T := inter_subset_inter (Subset.refl _) t
  rw [split_pass v _ a]
  congr 2
  ext
  simp only [mem_sdiff,mem_inter]
  tauto

lemma absorbed (v : Vacuum D) (Λ : Region d) (t : I ⊆ T) :
    pass v Λ I * pass v Λ T = pass v Λ T := by
  rw [pass_split v Λ t,← Matrix.mul_assoc,(pass_proj v Λ I).sq]

lemma pass_mul (v : Vacuum D) (Λ I T : Region d) :
    pass v Λ I * pass v Λ T = pass v Λ (I ∪ T) := by
  have a := pass_split v Λ (subset_union_left : I ⊆ I ∪ T)
  have e : (I ∪ T) \ I = T \ (I ∩ T) := by ext; simp;tauto
  rw [a,e]
  nth_rw 1 [pass_split v Λ (inter_subset_right : I ∩ T ⊆ T)]
  rw [← Matrix.mul_assoc]
  have m := absorbed v Λ (inter_subset_left : I ∩ T ⊆ I)
  have k := congrArg conjTranspose m
  rw [conjTranspose_mul,(pass_proj v Λ I).herm.eq,(pass_proj v Λ (I ∩ T)).herm.eq] at k
  rw [k]

lemma pass_commute (v : Vacuum D) (Λ I T : Region d) :
    Commute (pass v Λ I) (pass v Λ T) := by
  show _ * _ = _ * _
  rw [pass_mul,pass_mul,union_comm]

lemma miss_commute (v : Vacuum D) (Λ I T : Region d) :
    Commute (miss v Λ I) (miss v Λ T) :=
  (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (pass_commute v Λ I T))

end Rotation
end Gibbs
