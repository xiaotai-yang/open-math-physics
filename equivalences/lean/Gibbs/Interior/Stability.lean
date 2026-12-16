import Gibbs.Interior.Collar

/-! # Indistinguishability on a region of arbitrary diameter with small energy in its collar -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}
variable {H : Sample d} {F : Family d} {G : Layout d} {J C D₀ c₀ : ℝ}
  {w : Vacuum ((Layout.data d).pair G)} {U₀ : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {L : Op (Block H)}
  {K : Energy (Bits Λ)} {ξ : State (Patch.Rep Λ)}

variable {α : ℕ}

def margin (d s : ℕ) (b : ℝ) := 2*(b*vol d (7*s))

def Protected (H : Sample d) (α m : ℕ) (δ : ℝ) :=
  ∀ (I : Region d) (i : I ⊆ H.sites), I.Nonempty → Small I (span α m) →
    ∀ ξ : State (Block H), wt ξ (Parent.region H.energy (hood H.sites I (4*m^2))) ≤ δ →
    ∀ L : Op (Block H), Local (Layout.data d) i L → ‖L‖ ≤ 1 →
    wt ξ L ≤ wt (reference H) L + 1/4

lemma protects (f : Frame w U₀ (reference H) τ C c)
    (p : Tests (H := H) w U₀ τ s M a b (envelope d c₀))
    (u : Admissible d M a (envelope d c₀)) (k : 0 < b)
    (t : M ≤ 3*m) (y : 7*s ≤ 3*m) (z : 1 ≤ m)
    (r₀ : remainder d c₀ m * vol d (span (α+8) m) ≤ 1/8192)
    (r₁ : profile d C c m * (1+(span α m:ℝ))^d ≤ 1/32) :
    Protected H α m (1/(8192*margin d s b)) := by
  intro I i j l ξ h L o q
  refine compare f ξ o l q ?_ r₁
  have g := iterate f p u k.le ξ (I := hood H.sites I m) hood_sub hood_sub t y
    (buffer z H.sites I)
  have v := (mul_le_mul_of_nonneg_left (enlarged i j l) (remainder_pos d c₀ m).le).trans r₀
  exact g.trans (cost (margin d s b) (mul_pos zero_lt_two (mul_pos k (vol_pos _ _))) h v)

end Gibbs.Interior
