import Gibbs.JumpPatch.Moment

/-! # Uniform resolvent splitting using only the actual accepted jump operators -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.JumpPatch
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}

open Direct Filter
variable {R k p : ℕ} {J C₀ e t : ℝ} {F : Family d} {H : Sample d}
  {w₀ : Vacuum ((Layout.data d).pair G)} {T₀ : State (G.V H.sites)}
  {W₀ : Op (Block H × G.V H.sites)} {O₀ : Op (Block H)}

open Sandwich GramLine


/-- The matrix in the right factor is a sum of squares of the unshifted jumps. -/
structure Splits (w : Vacuum ((Layout.data d).pair G)) (H : Sample d)
    (W : Op (Block H × G.V H.sites)) (x : Site d) (s p : ℕ) (t ε : ℝ)
    (E : Joint (Layout.data d) G H.sites) : Prop where
  small : Tiny ((Layout.data d).pair ((Layout.data d).pair G)) x p ε E
  vacuum : E * Sandwich.source (Λ:=H.sites) w (reference H).mat = 0
  action : ∀ Y : Op (Block H), test w W x * Sandwich.source (Λ:=H.sites) w Y =
    E * Sandwich.source (Λ:=H.sites) w (((1:Op (Block H))+(t:ℂ) • (show Op (Block H) from patch H x s))*Y)

def Works (F : Family d) (C c : ℝ) (p s : ℕ) (ε t : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
    {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)},
    Direct.Frame w W (reference H) T C c →
    ∀ x ∈ H.sites, Splits w H W x s p t ε (errorAt w H W x s t)

theorem uniform (u : Qualitative F) (b : Regular F) (q : 0 < C) (h : 0 < c)
    (p : ℕ) (l : 0 < ε) : ∃ (s : ℕ) (t : ℝ), 0 ≤ t ∧ Works F C c p s ε t := by
  have m := u.stretched b
  obtain ⟨R,J,j⟩ := b
  obtain ⟨A,a,v,z,n⟩ := double_profile j m
  obtain ⟨D,e,y,g,q₀⟩ := localized d R j.nonneg
  obtain ⟨k,w⟩ := wide_exists d
  obtain ⟨N,b₀⟩ := exists_nat_gt (Rows.minimum d R J 1)
  have c₁ := cost_small d (2*k*(2*p)) q h v z (half_pos (pow_pos l 2))
  have c₂ := late w R p j.nonneg q h y g l
  obtain ⟨s,t₀,t₁,t₂,t₃,t₄,t₅⟩ := (n.and (c₁.and (c₂.and
    ((eventually_ge_atTop 7).and ((eventually_ge_atTop N).and (eventually_ge_atTop (4*R))))))).exists
  have r := (profile_pos d v a s).le
  have r₀ := height_nonneg d R s J D r q c
  refine ⟨s,_,r₀,?_⟩
  intro H i G w₀ W T f x l₀
  obtain ⟨O,t⟩ := Patch.take_slice T (act W (miss w₀ H.sites {x}))
  have k₀ : (patch H x s).PosSemidef := psd _ _
  exact ⟨one f t l₀ j i t₀ r (b₀.le.trans (Nat.cast_le.mpr t₄)) (wide_square w) t₃ l
      (q₀ _ (j.range _ i) (j.incident _ i) _ _ t₅) y t₁ (t₂ _ r),
    error_zero f l₀ s k₀ r₀ (vanish H _),single w₀ W x s k₀ r₀⟩

end Gibbs.JumpPatch
