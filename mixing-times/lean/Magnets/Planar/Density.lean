import Magnets.Planar.Six
import Magnets.Planar.Branch
import Magnets.Contour.Accumulate

/-! # A uniform lower bound on branching after a fixed local modification -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

variable {c : Port} {σ : Pt → Bool} {f : Marks}

open Percolation.ReachOut
variable {M : ℕ} {ε δ : ℝ}

def floorProb (n : ℕ) := half^((n+2)^2*2) * half

lemma floor_pos (n : ℕ) : 0 < floorProb n := mul_pos (pow_pos half_pos' _) half_pos'

lemma open_cost (o : Pt) (n : ℕ) :
    floorProb n ≤ half^(axial (cube o (n+1))).card * half := by
  have v := Contour.axial_count (cube o (n+1))
  rw [cube_card] at v
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one fair.1 fair.2 v) fair.1

lemma lift_six (t : IsCube Λ) (q : Thick I Λ) (b : cube o (n+1) ⊆ I)
    (f : OpenThree o (n+1) I (F ∩ axial Λ)) (g : ClosedThree o n Λ (exits K o n r F)) :
    Fork ((F ∪ axial (cube o (n+1))) ∩ axial Λ) (cube o (n+1)) (Λ \ I) := by
  have h : ClosedBy (exits K o n r F) (F ∩ axial Λ) :=
    fun _ m k => (mem_sdiff.mp (mem_takeBack.mp m).2).2 (mem_inter.mp k).1
  rw [union_inter_distrib_right,inter_eq_left.mpr (axial_mono (b.trans q.1))]
  exact branch t q.1 b inter_subset_right (filter_subset _ _) h
    f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2

lemma put_together (t : IsCube Λ) (q : Thick I Λ) (b : cube o (n+1) ⊆ I)
    (i : I ⊆ pad o (n+1) r) (j : Λ ⊆ pad o n r)
    (x : Enough (n+1) r o) (y : Enough n r o) :
    floorProb n ≤ chance half (axial Λ) (fun F =>
      Fork (inside F Λ) (cube o (n+1)) (Λ \ I)) := by
  let K := axial Λ ∪ (axial (sampleBox o (n+1) r) ∪ (axial (sampleBox o n r)).image cross)
  have a : axial Λ ⊆ K := subset_union_left
  have m : axial (sampleBox o (n+1) r) ⊆ K := subset_union_left.trans subset_union_right
  have l : (axial (sampleBox o n r)).image cross ⊆ K := subset_union_right.trans subset_union_right
  have u := six q b i j m l x y
  have v : axial (cube o (n+1)) ⊆ K := (axial_mono (b.trans q.1)).trans a
  apply (open_cost o n).trans
  apply (mul_le_mul_of_nonneg_left u (pow_nonneg fair.1 _)).trans
  apply le_trans (force_open (B:=fun F => Fork (F ∩ axial Λ) (cube o (n+1)) (Λ \ I))
    fair v (fun _ _ j => lift_six t q b j.1 j.2))
  rw [chance_restrict half a (fun F => Fork F (cube o (n+1)) (Λ \ I))]
  exact le_of_eq (chance_iff _ (fun F m => by
    rw [inside_eq (show Internal Λ F from fun _ g => axial_internal _ _ (m g))]))

theorem many_forks (h : percolates 2 half) :
    ∃ n : ℕ, ∀ {Λ I : Region 2}, IsCube Λ → Thick I Λ →
    ∀ {o : Pt}, cube o (n+1) ⊆ I →
      floorProb n ≤ chance half (axial Λ) (fun F =>
        Fork (inside F Λ) (cube o (n+1)) (Λ \ I)) := by
  obtain ⟨n,m⟩ := likely h (by norm_num : (0:ℝ) < 1/12)
  refine ⟨n,?_⟩
  intro Λ I t q o b
  obtain ⟨a,x⟩ := pad_contains o (n+1) I
  obtain ⟨c,y⟩ := pad_contains o n Λ
  let r := n+a+c
  have k : n ≤ r := by unfold r;omega
  exact put_together t q b (x r (by unfold r;omega)) (y r (by unfold r;omega))
    (m _ (Nat.le_succ _) r k o) (m _ le_rfl r k o)

end Planar
end Magnets
