import Gibbs.Shell.Energy

/-! # Removing centers outside a buffer only costs an exponential tail -/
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

def whole (Z : Sample d) := Parent.region Z.energy Z.sites

lemma real (Z : Sample d) : (whole Z).IsHermitian := (Parent.region_psd _ _).isHermitian

def Truncates (Z : Sample d) (T L b : ℝ) : Prop :=
  ∀ {I : Region d} (i : I ⊆ Z.sites), I.Nonempty → ∀ A : Op (Block Z),
    Local (Layout.data d) i A → ‖A‖ ≤ 2 → ∀ {S : Region d}, S ⊆ Z.sites →
    ∀ r : ℕ, hood Z.sites I r ⊆ S → ∀ n : ℕ,
    let B := run (real Z) T A n
    ‖ham T (whole Z) B - ham T (Parent.region Z.energy S) B‖ ≤
      2^n * (L * I.card * exp (-b*r))

lemma apply_tail (t : Tail d a C T L b) {Y : Index d → Op (Block Z)}
    (e : Expansion (Layout.data d) (Λ := Z.sites) (fun x => Parent.region Z.energy {x})
      Y C a N) : Truncates Z T L b := by
  intro I i h A w s S m r u n B
  have q : whole Z = Front.total Y C (items Z.sites N) := by
    rw [whole,region _ (Subset.refl _)]
    exact (e.sum (Subset.refl _)).symm
  have y : ∀ x ∈ Z.sites \ S, r ≤ radius h x := by
    intro x hx
    obtain ⟨l,k⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun a => k (u ((radius_iff h l).mp a))
  have z : whole Z = Front.total Y C (items (Z.sites \ S) N) + Parent.region Z.energy S := by
    rw [whole,region _ (Subset.refl _),region _ m]
    exact e.chop m
  have g := t e.series (real Z) q h (e.start h w s) sdiff_subset r y n
  rw [z,ham_add,add_sub_cancel_right]
  exact g

theorem tail (u : Regular F) (t : 0 < T) :
    ∃ L b : ℝ, 0 < L ∧ 0 < b ∧ ∀ Z ∈ F, Truncates Z T L b := by
  obtain ⟨R,J,j⟩ := u
  obtain ⟨D,a,l,v,h⟩ := Parent.localization d R j.nonneg
  obtain ⟨L,b,y,z,k⟩ := outside d (show 0 < a/5 by positivity) t (factor_pos l a)
  refine ⟨L,b,y,z,fun Z m => ?_⟩
  obtain ⟨N,Y,e⟩ := parent_series l v (h Z (j.range Z m) (j.incident Z m))
  exact apply_tail k e

end Gibbs.Shell
