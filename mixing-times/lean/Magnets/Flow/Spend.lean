import Magnets.Flow.Word

/-! # Telescoping over a product on a distant set -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)

lemma combine_cost {x y z u v w c : ℝ} (k : 0 ≤ c)
    (i : c*|y-x| + v ≤ u) (j : c*|z-y| + w ≤ v) : c*|z-x| + w ≤ u := by
  linarith only [i,j,mul_le_mul_of_nonneg_left (abs_sub_le z y x) k]

namespace Guard

theorem spend (g : Guard s a C L A B) (h : Tiny δ C) (w : Word s δ S G) (l : Free L S) :
    ∃ B', Guard s a C (unused L S) (A*G) B' ∧
      ∀ i ∈ unused L S, ∀ {P}, Point s i P → ∀ n : ℕ, (∀ y ∈ S, ¬ Near n i.val y) →
        exp (a*n) * |obs (A*G) P - obs A P| + row (unused L S) B' i ≤ row L B i := by
  induction w generalizing L A B with
  | nil =>
    rw [unused_empty,mul_one]
    exact ⟨B,g,fun i _ _ _ _ _ => by simp⟩
  | @atom k K t v e =>
    have f := l k (mem_singleton_self _)
    rw [unused_single]
    exact ⟨_,g.next h f v e,fun i u _ p n d => g.charge h f v e u p
      (d _ (mem_singleton_self _))⟩
  | @pair S T G H v w d ih jh =>
    obtain ⟨B₁,g₁,c₁⟩ := ih g l.part
    obtain ⟨B₂,g₂,c₂⟩ := jh g₁ (l.rest d)
    rw [unused_union,← Matrix.mul_assoc]
    refine ⟨B₂,g₂,?_⟩
    intro i m P p n y
    exact combine_cost (exp_pos _).le
      (c₁ i (mem_unused.mp m).1 p n (fun x z => y x (mem_union_left _ z)))
      (c₂ i m p n (fun x z => y x (mem_union_right _ z)))

lemma play (g : Guard s a C L A B) (h : Tiny δ C) (w : Word s δ S G) (l : Free L S) :
    ∃ B', Guard s a C (unused L S) (A*G) B' := by
  obtain ⟨B',p,_⟩ := g.spend h w l
  exact ⟨B',p⟩

lemma remote (g : Guard s a C L A B) (h : Tiny δ C) (w : Word s δ S G) (l : Free L S)
    (u : i ∈ unused L S) (p : Point s i P) (d : ∀ y ∈ S, ¬ Near n i.val y) :
    |obs (A*G) P - obs A P| ≤ C * exp (-a*n) := by
  obtain ⟨B',b,m⟩ := g.spend h w l
  have k := (le_add_of_nonneg_right (b.fund.nonneg i)).trans
    ((m i u p n d).trans (g.fund.total i (mem_unused.mp u).1))
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact k

end Guard
end Magnets.Lee.Flow
