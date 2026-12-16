import Gibbs.Interior.Balance
import Gibbs.Interior.Peel
import Gibbs.Interior.Monotone

/-! # Squared buffer width makes the volume loss harmless -/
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

lemma iterate (f : Frame w U₀ (reference H) τ C c) (p : Tests (H := H) w U₀ τ s M a b e)
    (u : Admissible d M a e) (k : 0 ≤ b) (ξ : State (Block H)) (i : I ⊆ H.sites)
    (j : S ⊆ H.sites) (l : M ≤ r) (h : 7*s ≤ r) (t : hood H.sites I (n*r) ⊆ S) :
    mass w (Λ := H.sites) (input U₀ f.unit ξ τ) I ≤
      ((1/2:ℝ)^n + 8*e r)*S.card + 2*(b*vol d (7*s))*wt ξ (Parent.region H.energy S) := by
  let V := input U₀ f.unit ξ τ
  let B := b*vol d (7*s)
  have y : 0 ≤ B := mul_nonneg k (vol_pos _ _).le
  have q : 0 ≤ e r := (u.2.1 r l).1
  let a₀ := S.card * (4*e r) + B * wt ξ (Parent.region H.energy S)
  have p₀ : 0 ≤ a₀ := add_nonneg (by positivity) (mul_nonneg y (pos ξ (Parent.region_psd _ _)))
  have step (T : Region d) (x : T ⊆ H.sites) (z : hood H.sites T r ⊆ S) :
      mass w (Λ := H.sites) V T ≤ 1/2 * mass w V (hood H.sites T r) + a₀ := by
    have o := balance f p u k ξ x l h
    rw [add_assoc] at o
    exact o.trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ((sub_hood x).trans z)))
        (by positivity))
      (mul_le_mul_of_nonneg_left (energy_mono H.energy ξ z j) y)))
  have z := repeated (f := mass w (Λ := H.sites) V) step p₀
    (fun T hT => (mass_le w V T).trans (Nat.cast_le.mpr (card_le_card hT))) i t
  apply z.trans
  unfold a₀ B
  exact le_of_eq (by ring)

end Gibbs.Interior
