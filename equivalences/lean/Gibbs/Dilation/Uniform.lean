import Gibbs.Dilation.Scale

/-! # A fixed linear repair radius, uniform in recursion depth -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
open Gibbs.Seams
open Gibbs.Placement
namespace Gibbs.Dilation
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}
variable {H : Clip}
variable {l h r₀ t₀ : ℤ} {i₁ i₂ : Index}
variable {J : Pane}

def factor : ℤ := 40*(N*N)
lemma factor_pos : 0 < factor := mul_pos (by decide) (mul_pos large large)

lemma factor_large : 40 ≤ factor := by
  have := mul_le_mul_of_nonneg_left wide.le large.le
  have := wide
  unfold factor
  omega

theorem uniform (hr : 0 < r) (l : Wide P (N*N*2*r)) (d : N*N*2*r < length k)
    (v : factor*r ≤ r₀) (h : Annulus (board k w g) P f z r r₀) :
    ∃ u, Fixed (board k w g) P f z r r₀ u := by
  obtain ⟨n,b,i⟩ := suitable hr
  have o : n+1 < k := by
    by_contra! e
    have j : length k ≤ length (n+1) := pow_le_pow_right₀ wide.le e
    omega
  have j : Wide P (length (n+1)) := fun a =>
    le_trans (by exact mul_le_mul_of_nonneg_left i (by decide)) (l a)
  have a : 10*length (n+1) ≤ r₀ := by
    have y : factor*r = 20*(N*N*2*r) := by unfold factor;ring
    have := len_pos (n+1)
    omega
  have e : k = n+1+(k-(n+1)) := by omega
  rw [e] at h ⊢
  exact at_scale (by omega) hr.le b j a h

end Gibbs.Dilation
