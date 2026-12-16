import Gibbs.Sandwich.Certificate
import Gibbs.Expense.Uniform

/-! # A common resolvent splitting for every sample, site and exact preparation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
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


def Works (F : Family d) (C c : ℝ) (p s : ℕ) (ε t : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
    {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)},
    Direct.Frame w W (reference H) T C c →
    ∀ x ∈ H.sites, Splits w H W x s p t ε (remAt w H W x s t)

theorem uniform (u : Qualitative F) (b : Regular F) (q : 0 < C) (h : 0 < c)
    (p : ℕ) (l : 0 < ε) : ∃ (s : ℕ) (t : ℝ), 0 < t ∧ Works F C c p s ε t := by
  have m := u.stretched b
  obtain ⟨R,J,j⟩ := b
  obtain ⟨A,a,v,z,n⟩ := double_profile j m
  obtain ⟨D,e,y,g,q₀⟩ := Parent.localization d R j.nonneg
  obtain ⟨k,w⟩ := wide_exists d
  obtain ⟨N,b₀⟩ := exists_nat_gt (Rows.minimum d R J 1)
  have c₁ := cost_small d (k*(2*p)) q h v z (pow_pos l 2)
  have c₂ := late w R p j.nonneg q h y g l
  obtain ⟨s,t₀,t₁,t₂,t₃,t₄⟩ := (n.and (c₁.and (c₂.and
    ((eventually_ge_atTop 7).and (eventually_ge_atTop N))))).exists
  have r := (profile_pos d v a s).le
  have r₀ := Resolvent.scale_pos d R s J r q c
  refine ⟨s,_,r₀,?_⟩
  intro H i G w₀ W T f x l₀
  obtain ⟨O,t⟩ := Patch.take_slice T (act W (miss w₀ H.sites {x}))
  exact split_at f l₀ r₀.le
    (one f t l₀ j i t₀ r (b₀.le.trans (Nat.cast_le.mpr t₄)) w t₃ l
      (q₀ _ (j.range _ i) (j.incident _ i) _) y g t₁ (t₂ _ r))

end Gibbs.Sandwich
