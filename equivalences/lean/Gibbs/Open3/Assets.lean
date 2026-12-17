import Gibbs.Open3.Scales

/-! # Common hypotheses for the positive and complex evaluations -/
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

def unitPrice (c : Scales d) (_ : Site d) := (exp (-c.e.K) : ℂ)

lemma price_norm (c : Scales d) (x : Site d) : ‖unitPrice c x‖ = exp (-c.e.K) :=
  Complex.norm_of_nonneg (exp_pos _).le

lemma price_bright (c : Scales d) (x : Site d) : Bright (unitPrice c x) :=
  Bright.real (exp_pos _).le

/-- A tangential edge on two pinned faces incurs both penalties. -/
def Slab.corners (S : Slab d) (E : Region d) := S.face E ∩ S.caps E

def Slab.price (S : Slab d) (E : Region d) (c : Scales d) (x : Site d) :=
  unitPrice c x * if x ∈ S.corners E then unitPrice c x else 1

lemma Slab.price_le (S : Slab d) (E : Region d) (c : Scales d) (x : Site d) :
    ‖S.price E c x‖ ≤ exp (-c.e.K) := by
  rw [Slab.price,norm_mul,price_norm]
  apply mul_le_of_le_one_right (exp_pos _).le
  split
  · rw [price_norm]
    exact c.tiny.trans c.δ_le
  exact norm_one.le

lemma Slab.price_real (S : Slab d) (E : Region d) (c : Scales d) (x : Site d) :
    Bright (S.price E c x) := by
  apply (price_bright c x).mul
  split
  · exact price_bright c x
  exact Bright.one

def SignalReal (A : Sensor Λ) := ∀ X ⊆ Λ, ∀ s, Bright (A X s)

structure Tested (c : Scales d) (A : Sensor Λ) : Prop where
  simple : Simple A
  bound : ∀ X ⊆ Λ, ∀ s, ‖A X s‖ ≤ c.δ ^ X.card

namespace Tested
variable (m : Tested c A)
include m

theorem ready (z : Bath.Regular H) (l : c.e.FitsBox Λ H.n) (i : H.discount = c.t)
    (w : ‖H.field‖ ≤ exp (-c.α+1)) (p : ∀ x ∈ H.allowedSites, ‖H.price x‖ ≤ exp (-c.e.K)) :
    c.e.Admits H A := by
  refine ⟨l,z,m.simple,⟨c.e.g.activity_pos.le,fun x j =>
    (p x j).trans (c.tiny.trans c.ordinary),i.symm ▸ c.t_pos.le,i.symm ▸ c.t_lt,?_,?_⟩,
    bare_fits (fun x j => (p x j).trans (c.tiny.trans c.fast)) ?_ c.e.fast.activity_pos.le⟩
  · rw [i];exact c.small_mark w
  · exact fun _ j _ => (m.bound _ j _).trans (pow_le_pow_left₀ c.pos.le c.ordinary _)
  exact fun _ j _ => (m.bound _ j _).trans (pow_le_pow_left₀ c.pos.le c.fast _)

omit m in
theorem tube {M : Sensor S.sites} (m' : Tested c M)
    {H' : Bath S.sites} (p : ∀ x ∈ H'.allowedSites, ‖H'.price x‖ ≤ exp (-c.e.K)) :
    Affordable H' M c.aux (exp (c.α+1)) := by
  exact ⟨m'.simple,c.small,one_le_exp (by linarith [c.large]),
    fun _ j => (p _ j).trans c.checks,fun _ j _ =>
      (m'.bound _ j _).trans (pow_le_pow_left₀ c.pos.le c.reciprocal _)⟩

lemma real (r : SignalReal A) (l : H.discount = c.t) (t : H.field = (c.t:ℂ))
    (p : ∀ x, Bright (H.price x)) : RealLaw H A :=
  ⟨p,l.symm ▸ c.t_pos.le,l.symm ▸ c.t_lt,by rw [l,t],r,m.simple.unit⟩

end Tested
end Gibbs.Open3
