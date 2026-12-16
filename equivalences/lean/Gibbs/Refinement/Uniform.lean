import Gibbs.Refinement.Package

/-! # One quadratic recurrence for all three bounds -/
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
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}


private lemma double_sqrt (p : 0 ≤ δ) (b : DoubleAt F a k s δ) :
    DoubleAt F a k s ((sqrt δ)^2) := by rwa [sq_sqrt p]

private lemma prep_sqrt {P : Pack d} (p : 0 ≤ δ) (b : Prepared H P a s δ) :
    Prepared H P a s ((sqrt δ)^2) := by rwa [sq_sqrt p]

theorem uniform (d R : ℕ) (p : 0 ≤ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ F : Family d, Bounds F R J →
      ∀ s : ℕ, 0 < s → R ≤ s → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ room d →
      BoundaryAt F (input d) s x → Stage F s x (C*(x^2+exp (-c*s))) := by
  have b := bounded d R p
  obtain ⟨K,m,q,r,h⟩ := b.grid_input (test d) 6
  obtain ⟨D,n,l,e,a⟩ := b.unitary_preparation (initial d)
  obtain ⟨B,f,t,i,z⟩ := b.improve_uniform (input d)
  have g : DecayAt 16 (fun s x => K*(x^16+exp (-m*(s:ℝ)))) :=
    ⟨K,m,q,r,fun _ _ _ _ => le_rfl⟩
  have j : DecayAt 4 (fun s x => D*(x^4+exp (-n*(s:ℝ)))) :=
    ⟨D,n,l,e,fun _ _ _ _ => le_rfl⟩
  have u : DecayAt 2 (fun s x => B*(x^2+exp (-f*(s:ℝ)))) :=
    ⟨B,f,t,i,fun _ _ _ _ => le_rfl⟩
  obtain ⟨C,c,y,o,w⟩ := total_decay d g j u
  refine ⟨C,c,y,o,fun F sub s ps rs x px bx rx v => ?_⟩
  have k := contains sub
  have v' : BoundaryAt F (need d) s x := restrict v (Nat.le_add_left _ _)
  have vh := (h F k s rs x px bx (restrict v (Nat.le_add_right _ _))).1
  have va := a F k s ps rs x px bx (restrict_test v')
  have vz := z F k s ps rs x px bx v'
  exact stage ps (sqrt_nonneg _) px rx (by positivity) (sqrt_nonneg _) vz
    (double_sqrt (by positivity) vh) (fun H m => prep_sqrt (by positivity) (va H m))
    (w s x px bx)

end Refinement
end Gibbs
