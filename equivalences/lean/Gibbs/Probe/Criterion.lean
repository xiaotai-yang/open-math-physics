import Gibbs.Probe.Site

/-! # Combining the two tests on a single site -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W Z : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {M : Sample d} {V₀ : Interaction d}
  {w : Vacuum (D.pair G)} {U₀ : Op (D.V Λ × G.V Λ)}
variable {Ω : Op (Patch.Rep Λ × G.V Λ)}
  {v : Vacuum ((Layout.data d).pair G)} {H₀ : Op (Bits Λ)}
variable {X₀ : Op (space G Λ)} {Y₀ : Op (Patch.Rep Λ)}
variable {L : ℝ} {B₀ : Region d} {U₁ : Op (Patch.Rep M.sites × G.V M.sites)}
variable {W₁ : Op (Patch.Rep M.sites × G.V M.sites)}
  {τ : State (G.V M.sites)} {C c₀ α D₀ D₁ : ℝ}


def mismatch (d R : ℕ) (J L : ℝ) (s : ℕ) (B : Region d) :=
  B.card * (Parent.bound d R J * L * exp (-Parent.radiusRate d R J*s))

variable {F : Family d}

theorem at_site (bounds : Bounds F R J) (mem : M ∈ F)
    (double : DoubleAt F 2 6 m α) (yα : 0 ≤ α) (min0 : Rows.minimum d R J 1 ≤ m)
    (p : Cross.Window M V₀ T S Z R n (n^4) J L ε)
    (y : Cross.Window M (mirror V₀) T S Z R n (n^4) J L ε)
    (f : Direct.Frame v W₁ (Purity.reference M) τ C c₀)
    (tr : Truncates (reg G) (Λ := M.sites) W₁ U₁ (Direct.profile d C c₀ (n^4)))
    (h : Range (reg G) (Λ := M.sites) U₁ (n^4))
    (g : good v h (Cross.perturbed M V₀) δ K)
    (b : 0 ≤ δ) (q : δ * vol d (n^4) ≤ 1)
    (j : z ∈ M.sites) (e : δ*Z.card ≤ 1/2)
    (a : hood M.sites S (n^4) ⊆ Z) (u : hood M.sites {z} (4*n^4) ⊆ Z)
    (c₁ : hood M.sites (Direct.boxAt M.sites z m) (n^4+R+R) ⊆ T)
    (t : 0 < γ)
    (l : 2 * price M.sites Z (Direct.boxAt M.sites z m) R n (n^4) J L ε ≤ γ * (δ/64))
    (small : Triple.approx d C c₀ (n^4) + (Direct.budget d m α C c₀ +
      Direct.weight d R J (Direct.countAt d m) *
        (γ + mismatch d R J L (n^4) (Direct.boxAt M.sites z m))) ≤ (δ/64)^2) :
    ∃ Q, LocalTest.Removal v (counted G M.sites) (observe v h (Cross.perturbed M V₀))
      δ K z Z Q := by
  refine eliminate p y h g b q j e a u c₁ t l ?_
  intro P proj k
  obtain ⟨A,a₀⟩ : ∃ A, Direct.Readout v W₁ τ z A :=
    Patch.take_slice τ (act W₁ (miss v M.sites {z}))
  have cap := f.compare a₀ j bounds mem double min0
  have i : Direct.boxAt M.sites z m ⊆ S :=
    ((sub_hood (show Direct.boxAt M.sites z m ⊆ M.sites from hood_sub)).trans c₁).trans p.inner
  have bc := p.compare i c₁
  have pos : 0 ≤ Direct.budget d m α C c₀ := by
    have := Direct.profile_pos d f.coeff c₀ m
    unfold Direct.budget
    positivity
  exact Triple.failure f tr h j a₀ cap pos (exp_pos _).le p.localSet proj k bc
    (by positivity) small

end Gibbs.Probe
