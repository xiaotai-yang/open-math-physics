import Gibbs.Bicolor.Covariance

/-! # Uniform estimates for families of binary constraint Hamiltonians -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

theorem robust {G : Family d} (n : 0 < p) (P : Scale d R L) (l : k+k ≤ R) (r : R ≤ L)
    (z : p ≤ P.q)
    (e : ∀ S ∈ G, Base S.sites S.D k g ∧
      ∃ Z : Code S.sites, coded Z (total S.sites S.D) p ∧ Strong Z k R L) :
    Robust G := by
  intro b
  obtain ⟨δ,i,t⟩ := Marked.uniform d k g (marks_pos n d k g) b
  refine ⟨δ,i,OneSidedClusters.clusters ⟨pref R L,spanRate R L,
    lt_of_lt_of_le zero_lt_two (pref_ge R L),rate_pos R L,?_⟩⟩
  rintro _ ⟨S,hS,V,v,x,y,rfl⟩ X Y hx hy j _ m o A B
  obtain ⟨a,Z,h,s⟩ := e S hS
  obtain ⟨F,u⟩ := t a x y
  have w := two_point a n h u v (S.change V v).energy
    ((S.change_energy V v).trans (congrArg (· + total S.sites V) S.energy_mat)) s l r P z hx hy j o
    (Supported.of_local hx A) (Supported.of_local hy B)
  have p₀ : 0 < pref R L := lt_of_lt_of_le zero_lt_two (pref_ge R L)
  exact w.trans (mul_le_mul (mul_le_mul_of_nonneg_left (localOp_norm _ _) (by positivity))
    (localOp_norm _ _) (norm_nonneg _) (by positivity))

theorem zeros {G : Family d} (n : 0 < p) (P : Scale d R L) (l : k+k ≤ R) (r : R ≤ L)
    (z : p*2 ≤ P.q)
    (e : ∀ S ∈ G, Base S.sites S.D k g ∧
      ∃ Z : Code S.sites, coded Z (total S.sites S.D) p ∧ SplitAt Z k R L ∅ ∅) :
    ZeroFree G := by
  intro b
  obtain ⟨δ,i,t⟩ := nonvanishing d k R L g n P l r z b
  refine ⟨δ,i,?_⟩
  intro S hS V x y
  obtain ⟨a,Z,h,s⟩ := e S hS
  rw [S.energy_mat]
  exact t a h s x y


end Gibbs.Bicolor
