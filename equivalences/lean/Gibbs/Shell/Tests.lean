import Gibbs.Shell.Approximate
import Gibbs.Conditioning.Exterior

/-! # The iterate is exponentially close to an observable on twice the buffer -/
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

def fee (T L b D a : ℝ) (Λ I : Region d) (r : ℕ) :=
  2*(L * I.card * exp (-b*r) + 4*T*((hood Λ I r).card * (D*exp (-a*r))))

theorem Truncates.approx (m : Truncates Z T L b) (t : 0 ≤ T)
    (v : ∀ S, Parent.Localized Z S D a)
    (i : I ⊆ Z.sites) (h : I.Nonempty) (A : Op (Block Z))
    (x : A.IsHermitian) (w : Local (Layout.data d) i A) (s : ‖A‖ ≤ 2) (r n : ℕ) :
    Detector.Approx ((Layout.data d).incl (hood_sub : hood Z.sites I (2*r) ⊆ Z.sites))
      (run (real Z) T A n) (2^n * fee T L b D a Z.sites I r) := by
  let S := hood Z.sites I r
  let W := hood Z.sites I (2*r)
  have u : hood Z.sites S r ⊆ W := double_hood (by omega : r+r ≤ 2*r)
  have j : W ⊆ Z.sites := hood_sub
  obtain ⟨P,g,l,e⟩ := symm_local (D₀ := Layout.data d)
    (Parent.region_psd Z.energy S).isHermitian ((v S).2 r)
  obtain ⟨Q,k⟩ := l.up u j
  have q := hermitian_of ((Layout.data d).incl j) (show
    (((Layout.data d).incl j) Q).IsHermitian from k.symm ▸ g)
  unfold fee
  refine local_run (real Z) ((Layout.data d).incl j) x (w.up (sub_hood i) j) Q q ?_ n
  intro y B
  rw [←k] at e
  exact combine_error t ((bounded (real Z) T A y).trans s)
    (m i h A w s hood_sub r (Subset.refl _) y) e

end Gibbs.Shell
