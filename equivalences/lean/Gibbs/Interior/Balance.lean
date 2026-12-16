import Gibbs.Interior.Counts

/-! # Energy controls local failures up to half the failures in the larger set -/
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

lemma subtract (ρ : State μ) (A B : Op μ) (b : ℝ) :
    wt ρ (A - (b:ℂ) • B) = wt ρ A - b * wt ρ B := by
  rw [wt,State.mean_diff,Complex.sub_re,State.mean_smul,Rows.real_part]
  rfl

lemma identity (f : Frame w U₀ (reference H) τ C c)
    (t : Readout w U₀ τ z L) (ξ : State (Block H)) (s : ℕ) (b : ℝ) :
    wt (input U₀ f.unit ξ τ) (charged (G := G) H U₀ L z s b) =
      wt (input U₀ f.unit ξ τ) (miss w H.sites {z}) -
      b * wt ξ (Parent.region H.energy (boxAt H.sites z s)) := by
  have u := lift_mean f.unit ξ τ (penalty H (boxAt H.sites z s) L b)
  have v := (Patch.Slice.mean t ξ).trans
    (input_mean f.unit ξ τ (miss w H.sites {z})).symm
  exact u.trans ((subtract ξ L _ b).trans
    (congrArg (fun x : ℂ => x.re - b*wt ξ (Parent.region H.energy (boxAt H.sites z s))) v))

def Tests (w : Vacuum ((Layout.data d).pair G))
    (U₀ : Op (Block H × G.V H.sites)) (τ : State (G.V H.sites))
    (s M : ℕ) (a b : ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ z ∈ H.sites, ∀ L, Readout w U₀ τ z L →
    Around w (Λ := H.sites) (charged (G := G) H U₀ L z s b) z M a e

lemma balance (f : Frame w U₀ (reference H) τ C c) (p : Tests (H := H) w U₀ τ s M a b e)
    (u : Admissible d M a e) (k : 0 ≤ b) (ξ : State (Block H)) (i : I ⊆ H.sites)
    (l : M ≤ r) (h : 7*s ≤ r) :
    mass w (Λ := H.sites) (input U₀ f.unit ξ τ) I ≤
      1/2 * mass w (Λ := H.sites) (input U₀ f.unit ξ τ) (hood H.sites I r) +
      I.card * (4*e r) + b*vol d (7*s)*wt ξ (Parent.region H.energy (hood H.sites I r)) := by
  have test (x : Site d) : ∃ L : Op (Block H), Readout w U₀ τ x L :=
    Patch.take_slice τ (act U₀ (miss w H.sites {x}))
  choose F t using test
  let Z := fun x => charged (G := G) H U₀ (F x) x s b
  have q : ∀ x ∈ I, Around w (Λ := H.sites) (Z x) x M a e :=
    fun x y => p x (i y) _ (t x)
  have y := telescope q u (sub_hood i) (Subset.refl _) l (input U₀ f.unit ξ τ)
  have eq : ∑ x ∈ I, wt (input U₀ f.unit ξ τ) (Z x) =
      ∑ x ∈ I, (wt (input U₀ f.unit ξ τ) (miss w H.sites {x}) -
        b * wt ξ (Parent.region H.energy (boxAt H.sites x s))) :=
    sum_congr rfl fun x _ => identity f (t x) ξ s b
  rw [sum_sub_distrib,←Finset.mul_sum] at eq
  have res := eq.symm.le.trans y
  have t₀ := count H.energy ξ (sub_hood i) hood_sub (hood_mono h)
  rw [mul_assoc b]
  exact (sub_le_iff_le_add.mp res).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left t₀ k))

end Gibbs.Interior
