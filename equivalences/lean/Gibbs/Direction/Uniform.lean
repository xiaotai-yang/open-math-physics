import Gibbs.Direction.Annihilator
import Gibbs.Expense.Uniform

/-! # A single family of physical rows generates all localized annihilators -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Direction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight Expansion

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {M : ListCoeff H G} {Z : Joint H G} {A : Op (Block H)} {i : H.sites}


/-- No preparation or auxiliary register occurs in this conclusion. -/
def Generates (B : Bins r ε) (H : Sample d) (p q : ℕ) (b : ℝ) :=
  ∀ (i : H.sites) {A : Op (Block H)} {a : ℝ},
    Tiny (FinitePatch.base d) i.val (p+need d p q) a A → A * (reference H).mat = 0 →
    ∃ N : Native H,
      (∀ (y : H.sites) j r, Tiny (FinitePatch.base d) i.val p
        (a*b*Weight.w q i.val y.val) (N y j r)) ∧ A = natural B H N

theorem uniform (h : Qualitative F) (l : Regular F) (p q : ℕ) :
    ∃ (r ε b z : ℝ) (B : Bins r ε), 0 < b ∧ 0 < z ∧ ∀ H ∈ F,
      (∀ y : H.sites, ∀ j u, Tiny (FinitePatch.base d) y.val p b (atSeed (last B u) H y j)) ∧
      Generates B H p q z := by
  obtain ⟨_,C,c,_,i,j,t⟩ := Expense.uniform h l
  obtain ⟨u,u₀,m⟩ := Contract.constant d (p+need d p q) i j
  obtain ⟨z,z₀,k⟩ := Contract.constant d p i j
  obtain ⟨r,ε,b,B,v,e⟩ := Expansion.uniform h l i j p q
  refine ⟨r,ε,b,_,B,v,price_pos d p q u₀ v z₀,?_⟩
  intro H g
  obtain ⟨_,f⟩ := t H g
  obtain ⟨W,T,y,_⟩ := f.prepared
  obtain ⟨M,a⟩ := (e g).2 y
  exact ⟨(e g).1,fun _ _ _ n x => native y a v m k n x⟩

end Gibbs.Direction
