import Gibbs.Shell.Decomposition

/-! # One common radius works at every center -/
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

structure Expansion (D₀ : Layout d) (U : Site d → Op (D₀.V Λ))
    (Y : Index d → Op (D₀.V Λ)) (C a : ℝ) (N : ℕ) : Prop where
  placed : ∀ x ∈ Λ, Supported D₀ x (fun n => Y (x,n))
  bound : ∀ p ∈ items Λ N, ‖Y p‖ ≤ exp (-(5*a)*p.2)
  exact_sum : ∀ x ∈ Λ, ∑ n ∈ range (N+1), (C:ℂ) • Y (x,n) = U x

variable {P : Site d → Op (D₀.V Λ)} {Y : Index d → Op (D₀.V Λ)}

lemma expansion (l : 0 < D) (v : 0 < a) (h : ∀ x ∈ Λ, Approximable D₀ x (P x) D a) :
    ∃ N Y, Expansion D₀ P Y (factor D a) (a/5) N := by
  choose n k using fun x : Λ => hood_all Λ (singleton_nonempty x.val)
  let N := Finset.univ.sup n
  have z (x : Λ) : each Λ N x.val = Λ := k x N (le_sup (mem_univ _))
  choose Q g b r using fun x : Λ => decompose v l (h x.val x.property) (z x)
  let Y : Index d → Op (D₀.V Λ) := fun p => if j : p.1 ∈ Λ then Q ⟨p.1,j⟩ p.2 else 0
  refine ⟨N,Y,?_,?_,?_⟩
  · intro x m
    simpa only [Y,dif_pos m] using g ⟨x,m⟩
  · intro p m
    have u := (mem_product.mp m).1
    simpa only [Y,dif_pos u,show 5*(a/5) = a by ring] using b ⟨p.1,u⟩ p.2
  intro x m
  simpa only [Y,dif_pos m] using r ⟨x,m⟩

lemma Expansion.sum (e : Expansion D₀ P Y C a N) (l : S ⊆ Λ) :
    Front.total Y C (items S N) = ∑ x ∈ S, P x := by
  rw [Front.total,items,sum_product]
  exact sum_congr rfl fun x u => e.exact_sum x (l u)

end Gibbs.Shell
