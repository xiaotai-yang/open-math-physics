import Gibbs.Shell.Normalize

/-! # Stop the telescoping series as soon as the neighborhood covers the volume -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

def Approximable (D₀ : Layout d) (x : Site d) (U : Op (D₀.V Λ)) (D a : ℝ) :=
  U.IsHermitian ∧ ‖U‖ ≤ D ∧ ∀ n : ℕ, ∃ V,
    Local D₀ (hood_sub : each Λ n x ⊆ Λ) V ∧ ‖V-U‖ ≤ D * exp (-a*n)

lemma approximate (l : 0 < D) (m : Approximable D₀ x U D a) (z : each Λ N x = Λ) :
    ∃ P : ℕ → Op (D₀.V Λ), Supported D₀ x P ∧
     (∀ n : ℕ, ‖P n-U‖ ≤ D * exp (-a*n)) ∧ P N = U := by
  have aux (n : ℕ) : ∃ V, V.IsHermitian ∧
      Local D₀ (hood_sub : each Λ n x ⊆ Λ) V ∧
      ‖V-U‖ ≤ D * exp (-a*n) ∧ (n=N → V=U) := by
    by_cases e : n = N
    · subst n
      refine ⟨U,m.1,?_,by rw [sub_self,norm_zero]; positivity,fun _ => rfl⟩
      exact (LocalTest.full D₀ U).up z.ge hood_sub
    obtain ⟨V,g,k,h⟩ := symm_local m.1 (m.2.2 n)
    exact ⟨V,g,k,h,fun f => (e f).elim⟩
  choose P g k h e using aux
  exact ⟨P,fun n => ⟨g n,k n⟩,h,e N rfl⟩

lemma decompose (j : 0 < a) (l : 0 < D) (m : Approximable D₀ x U D a)
    (z : each Λ N x = Λ) :
    ∃ Q : ℕ → Op (D₀.V Λ), Supported D₀ x Q ∧ (∀ n : ℕ, ‖Q n‖ ≤ exp (-a*n)) ∧
      ∑ n ∈ range (N+1), (factor D a:ℂ) • Q n = U := by
  obtain ⟨P,k,h,e⟩ := approximate l m z
  obtain ⟨Q,g,b,r⟩ := normalize (factor_pos l a) _ (increments k)
    (cost_inc j l m.2.1 P h)
  refine ⟨Q,g,b,?_⟩
  simp only [r,compressed,e]

end Gibbs.Shell
