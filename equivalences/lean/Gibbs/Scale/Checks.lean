import Gibbs.Scale.Bath

/-! # Verify all local assumptions using only the original sample -/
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
namespace Scale
variable {d R a k r s n M z : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

open Register.Vacuum
variable {G : Layout d} {ξ : State (Block H × G.V H.sites)}

lemma checks (v : H ∈ F) (j : DoubleAt F a 6 s δ) (E : Exterior H.sites S)
    (l : S ⊆ H.sites) (g : hood H.sites Q (6*s) ⊆ S)
    (e : LocalError H (ξ.onAlgebra (leftOp _ _)) H.sites n ε)
    (h : 6*s + a*s + 6*s ≤ n) :
    Checks (Layout.data d) G (reference H) (changed H E) ξ Q (a*s) δ ε δ := by
  intro I i u x m
  obtain ⟨p,y⟩ := j H v I i x m (6*s) le_rfl le_rfl
  have t : hood H.sites I (6*s) ⊆ S := by
    intro w b
    obtain ⟨c,o,f,k⟩ := mem_hood.mp b
    exact g (mem_hood.mpr ⟨c,o,u f,k⟩)
  refine ⟨near_changed p E t l,hood H.sites I (6*s),hood_sub,
    detects_data (forward i y),e hood_sub hood_sub ?_⟩
  exact fun x b y c => (small_hood m H.sites (6*s) x b y c).mono h

def bound (d M : ℕ) (δ ε : ℝ) := totalLoss d M (2*(δ+ε)+δ) + ε

lemma reduce (v : H ∈ F) (i : I ⊆ H.sites) (p : 0 ≤ δ) (q : 0 ≤ ε)
    (j : DoubleAt F a 6 s δ) (P : Pack d)
    (u : Prepared H P r n ε)
    (h : 6*s + a*s + 6*s ≤ n) (m : r+2*z+r = a*s) (t : 0 < z)
    (x : Small I n) (y : Small (hood H.sites I r) (M*z)) :
    InsensitiveAt H I i (r+r+6*s) (bound d M δ ε) := by
  obtain ⟨W,k,c⟩ := u
  intro E A
  have b := checks (G := P.layout) (ξ := readout (zeroData d) P (Λ := H.sites) k.unit)
    v j E hood_sub (double_hood (I := I) (a := r+r) (b := 6*s) le_rfl) c h
  rw [← m] at b
  let w := (zeroData d).pair P.initial
  have f : Accurate (changed H E) (reference H) i (bound d M δ ε) :=
    reduction (w := w) k i t (by positivity) y b (c i i x)
  exact return_physical E f A

end Scale
end Gibbs
