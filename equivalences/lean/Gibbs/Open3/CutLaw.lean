import Gibbs.Open3.Assets

/-! # The real small gas and its mixing bound on every open cut -/
noncomputable section
open Finset Real Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
open Bath Slab
variable {d T n : ℕ} {Λ E C : Region d} {S U : Slab d}
  {α B M N Q : ℝ} {e : Economy d} {w : ℂ}

variable {c : Scales d} {P F X Y : Region d} {Z : Code Λ}
  {A I J G : Sensor Λ} {H : Bath Λ} {x : Site d}

namespace Slab
variable {r : ℕ} {A₀ A₁ A₂ A₃ : Sensor U.sites} {a₁ a₂ a₃ : ℂ}

def realBath (U : Slab d) (E P : Region d) (n : ℕ) (c : Scales d) : Bath U.sites :=
  ⟨U.checks E,n,(U.checks E).cells,U.remaining E P,
    pinPrice (P ∩ U.sites) c.t (U.price E c),c.t,c.t,zeros U.sites⟩

lemma real_price (U : Slab d) (E P : Region d) (n : ℕ) (c : Scales d) (x : Site d) :
    ‖(U.realBath E P n c).price x‖ ≤ exp (-c.e.K) :=
  (pinPrice_le c.t_pos.le c.t_lt).trans (U.price_le E c x)

lemma real_law (m : Tested c A₀) (b : SignalReal A₀) :
    RealLaw (U.realBath E P n c) A₀ :=
  m.real b rfl rfl (fun _ => pinPrice_bright c.t_pos.le c.t_lt (U.price_real _ _ _))

namespace Instance
variable (v : Instance c.e c.α S n C) (u : Within U S)
include v u

lemma cut_ready (m : Tested c A₀) :
    c.e.Admits (U.realBath S.edges (S.family C) n c) A₀ := by
  apply m.ready (u.regular rfl v.layout.height_eq) (v.fits.cut u.sub) rfl _
    (fun x _ => real_price ..)
  change ‖(c.t:ℂ)‖ ≤ _
  rw [Complex.norm_of_nonneg c.t_pos.le,Scales.t,exp_le_exp]
  linarith

def cut_plan (v : Instance c.e c.α S n C) (u : Within U S) (m : Tested c A₀) (b : SignalReal A₀) :
    let H := U.realBath S.edges (S.family C) n c
    Optional.Plan H.objects (body U.sites c.e.T n) card (Bath.radius c.e.T) (H.gain A₀) := by
  intro H
  have j := v.layout.cut u
  have q : ∀ x ∈ H.allowedSites, ‖H.price x‖ ≤ exp (-c.e.K) := fun _ _ => real_price ..
  refine (v.cut_ready u m).plan rfl (Subset.refl _) q j ?_
  intro x i k
  have h : RealLaw H A₀ := real_law m b
  exact j.nonpositive rfl i k (m.tube q) c.large rfl c.t_lt rfl h.check b

theorem cut_mixing (m : Tested c A₀) (b : SignalReal A₀)
    (i : Probe A₀ A₁ X) (j : Probe A₀ A₂ Y)
    (q : Profile.PairAt A₁ A₂ A₃ U.sites X Y 50) (a : Dominates A₀ A₃)
    (x : X.Nonempty) (y : Y.Nonempty) (k : 50 ≤ r) (l : Apart r X Y) :
    let H := U.realBath S.edges (S.family C) n c
    H.raw A₁ = a₁ * H.raw A₀ → H.raw A₂ = a₂ * H.raw A₀ → H.raw A₃ = a₃ * H.raw A₀ →
    ‖a₃ - a₁*a₂‖ ≤ prefactor (Bath.radius c.e.T) * X.card * Y.card *
      exp (-decay (Bath.radius c.e.T)*r) := by
  have h := v.cut_ready u m
  exact raw_mixing h.regular m.simple (real_law m b) c.e.g.c h.weaken (v.cut_plan u m b)
    (fun _ _ => in_body _ _ _ _) u.complete remaining_disjoint remaining_sub
    i j q a x y k l

end Instance
end Slab
end Gibbs.Open3
