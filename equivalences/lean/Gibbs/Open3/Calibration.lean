import Gibbs.Open3.LineField

/-! # The reference small sum is a nonzero holomorphic normalizer -/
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

open Open3.Tube
variable {M₀ M₁ : Sensor S.sites} {D : ℂ → ℂ → Sensor S.sites}
   {β : ℂ} {H₀ : Bath S.sites}

def originSum (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (D : ℂ → ℂ → Sensor S.sites) (w : ℂ) :=
  (drive (S.reference P n c) c.α w).small (D w 0) ∅

lemma marked_diff (s : Bits Λ) (γ α : ℝ) (w : ℂ) (P : Region d) :
    DifferentiableAt ℂ (fun z => ∏ x ∈ P, marked γ (fugacity α z) s x) w := by
  induction P using Finset.induction_on with
  | empty => simp only [prod_empty]; exact differentiableAt_const _
  | @insert x P j ih =>
    simp only [prod_insert j]
    exact (((fugacity_diff _ _).mul_const _).const_add _ |>.div_const _).mul ih

lemma MatrixTests.origin_diff (h : MatrixTests S c D) (i : ‖w‖ < 1) :
    DifferentiableAt ℂ (S.originSum P n c D) w := by
  unfold originSum small Dilute.Z
  simp only [kernel_empty,patch,normal_eval,avg,tally,translate,drive]
  apply DifferentiableAt.fun_sum
  intro A j
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.div_const
  apply DifferentiableAt.fun_sum
  intro s _
  exact (h.regular w i _ (mask_sub.trans (flags_in (mem_powerset.mp j))) _).mul
    (marked_diff ..)

namespace Instance
variable (v : Instance c.e c.α S n C) (h : MatrixTests S c D)
include v h

theorem beam :
    Beam S S.edges C c.e c.aux c.α (S.reference (S.family C) n c) (fun u => D u 0) := by
  refine ⟨rfl,rfl,v.layout.tracks,v.layout.inside,?_,c.large,S.price_real S.edges c,
    h.real _ (zero_price _) rfl,?_,h.regular⟩
  · intro u i
    exact (h.base i).ready ((full S).regular rfl v.layout.height_eq) v.fits rfl
      (fugacity_le _ i.le) (fun x _ => S.price_le _ _ x)
  exact fun _ i => (h.base i).tube (fun x _ => S.price_le _ _ x)

lemma origin_ne (i : ‖w‖ < 1) : S.originSum (S.family C) n c D w ≠ 0 := by
  have a := (v.beam h).ready _ i
  exact small_ne a.regular a.simple a.gas _

lemma line_ready (i : ‖w‖ < 1) (j : ‖β‖ ≤ 3*c.e.K) :
    c.e.Admits (S.lineField (S.family C) n c w β) (D w β) := by
  apply (h.ready _ i _ j).ready ((full S).regular rfl v.layout.height_eq)
    v.fits rfl (fugacity_le _ i.le)
  intro x k
  change ‖sidePrice (S.price S.edges c) (S.side S.edges) β x‖ ≤ _
  rw [sidePrice_eq (mem_sdiff.mp k).2]
  exact S.price_le ..

lemma reverse_ready (i : ‖w‖ < 1) :
    c.e.Admits (S.reverseField (S.family C) n c w) (D w c.e.K) :=
  (h.ready _ i _ (K_price c)).ready ((full S).regular rfl v.layout.height_eq)
    v.fits rfl (fugacity_le _ i.le) (fun x _ => S.price_le _ _ x)

end Instance
end Slab
end Gibbs.Open3
