import Gibbs.Refinement.One

/-! # The initial unitary already has a quadratic vacuum error -/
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

def gear (d : ℕ) := memory d (4^d)
def origin (d : ℕ) := (zeroData d).pair (gear d).initial

lemma first_range (d s : ℕ) : Register.distance d s ≤ reach d s := by
  rw [reach,zoom_eq]
  omega

lemma initial_room (d s : ℕ) :
    6*(128*s)+(reach d s+2*pitch d s+reach d s)+6*(128*s) ≤ initial d*mesh d s := by
  have t : 100*reach d s ≤ initial d*mesh d s := by
    rw [initial,reach,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := mesh_ge d s; omega))
  have := margin d s
  unfold pitch
  omega

theorem seed {P : Pack d} (p : DoubleAt F (test d+6) 6 (128*s) (η^2)) (v : H ∈ F)
    (k : Prepared H P (Register.distance d s) (initial d*mesh d s) (ε^2))
    (e : 0 ≤ ε) (g : 0 ≤ η) :
    ∃ Ω, Good H ((zeroData d).pair P.initial) s (2*(η+ε)) Ω := by
  obtain ⟨Ω,u,y⟩ := k
  have h := widen u (first_range d s)
  refine ⟨Ω,h,?_⟩
  intro I i x
  rw [wt_loss _ _ i]
  rcases I.eq_empty_or_nonempty with t|t
  · subst I
    rw [loss_empty]
    exact sq_nonneg _
  have m := small_hood x H.sites (reach d s)
  have j : Small (hood H.sites I (reach d s)) ((test d + 6)*(128*s)) :=
    fun _ a _ b => (m _ a _ b).mono (by
      apply le_trans _ (test_bounds d s).1
      omega)
  have z := (p H v _ hood_sub (t.mono (sub_hood i)) j _ le_rfl le_rfl).2
  have a := detects_data (forward _ z)
  have b := y hood_sub hood_sub (fun _ c _ f =>
    (small_hood m H.sites (6*(128*s)) _ c _ f).mono (initial_room d s))
  have t := cell (D := Layout.data d) (G := P.layout) (w := (zeroData d).pair P.initial)
    (σ := reference H) (ρ := reference H) (δ := η^2) (ε := ε^2) (ζ := 0) h i a b
    (Within.refl _)
  exact t.trans (by nlinarith only [mul_nonneg e g,sq_nonneg ε,sq_nonneg η])

end Refinement
end Gibbs
