import Gibbs.Direct.Conclusion

/-! # The full failure count is bounded by the patch energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Expense
open Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}
variable {η : ℝ} {L : Op (Block H)}
variable {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
  {U₀ : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)}
  {M : ℕ} {z : Site d} {C D₀ e : ℝ} {E : ℕ → ℝ}
variable {D : H.sites → Op (Block H)}

def count (H : Sample d) (D : H.sites → Op (Block H)) (Z : Op H.Space) :=
  ∑ x, (trace ((Alignment.vec Z)ᴴ * (D x * Alignment.vec Z))).re

lemma count_eq (f : Direct.Frame w U₀ (reference H) τ C c)
    (t : ∀ x : H.sites, Readout w U₀ τ x.val (D x)) (k : Renders (Alignment.vec Z) ω) :
    count H D Z = losses w (Λ := H.sites) (input U₀ f.unit ω τ) := by
  unfold count
  refine Eq.trans ?_ (sum_coe_sort H.sites
    (fun x => wt (input U₀ f.unit ω τ) (miss w H.sites {x})))
  refine sum_congr rfl fun x _ => ?_
  rw [←k.mean,wt]
  exact congrArg Complex.re ((Patch.Slice.mean (t x) ω).trans
    (input_mean f.unit ω τ (miss w H.sites {x.val})).symm)

lemma double_price {u v a b ℓ : ℝ} (p : ℓ-b*u ≤ 1/2*ℓ)
    (q : u ≤ a*v) (k : 0 ≤ b) : ℓ ≤ 2*(b*a)*v := by
  have z := mul_le_mul_of_nonneg_left q k
  rw [←mul_assoc] at z
  linarith

lemma normalized (f : Direct.Frame w U₀ (reference H) τ C c)
    (t : ∀ x : H.sites, Readout w U₀ τ x.val (D x))
    (k : Renders (Alignment.vec Z) ω)
    (p : ∀ x : H.sites, Around w (Λ := H.sites)
      (charged (G := G) H U₀ (D x) x.val s b) x.val M a E)
    (v : Admissible d M a E) (j : 0 ≤ b) :
    count H D Z ≤ 2*(b*vol d (7*s))*Rows.patch H.energy H.sites Z := by
  have h := telescope p v (input U₀ f.unit ω τ)
  rw [count_eq f t k]
  exact double_price (le_trans (f.sum_identity t (render_vector k) s b).symm.le h) (sum_patch H Z s) j

end Gibbs.Expense
