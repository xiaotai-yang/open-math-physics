import Gibbs.Open3.Response
import Gibbs.Open3.Instrument
import Gibbs.Open3.Turn

/-! # Identifying the response, including the sign for all real perturbations -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

open Bath
variable {H J : Bath S.sites} {M N : Sensor S.sites} {U : ListOf d}
  {τ : Site d → ℝ} {g g' : Gas.Parameters d 50 480} {K W : ℝ}

open Bicolor
variable {gₜ : Gas.Parameters d 50 (2*size T)} {B₀ α : ℝ} {μ : ℂ} {ε : Bool}

open Real
open scoped ComplexConjugate
namespace Tracks
variable (a : Tracks S E T H.n H.paths C)
include a

lemma reality (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Affordable H M gₜ B₀) (l : ‖μ‖ ≤ B₀) (r : ‖μ⁻¹‖ ≤ B₀)
    (e : conj μ = μ) (p : ∀ y, Bright (H.price y))
    (m : ∀ W ⊆ S.sites, ∀ s, Bright (M W s)) :
    (S.variation T x H M μ).im = 0 := by
  have j : S.tube T H.n x ⊆ S.sites := hood_sub
  have q := fun W (k : W ⊆ S.tube T H.n x) => m W (k.trans j)
  have u := (a.instrument (ε := true) z i v h r).real (sparse _)
    (fun _ t => bias_real p (by rw [map_inv₀,e]) q t)
  have w := (a.instrument (ε := false) z i v h l).real (sparse _)
    (fun _ t => bias_real p e q t)
  rw [variation,channel,channel,Complex.sub_im,u,w,sub_zero]

lemma contrast (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Affordable H M gₜ B₀) (l : ‖H.field‖ ≤ B₀) (r : ‖H.field⁻¹‖ ≤ B₀)
    (e : H.field ≠ 0) (p : H.discount < 1) (o : H.offset = zeros S.sites)
    (j : ‖Open3.Tube.relative H.field S.m (S.variation T x H M H.field)‖ ≤ 1/2) :
    H.response M (S.sheet 1) (S.tube T H.n x) =
      Open3.Tube.contrast (Open3.Tube.relative H.field S.m (S.variation T x H M H.field)) := by
  have u : (H.discount:ℂ) ≠ 1 := by exact_mod_cast p.ne
  have f : ∀ s, H.code.read s = ∅ → character (S.path x) s = 1 :=
    fun s k => S.char_ground a.pins (a.path x i) (by rwa [← z])
  have b : S.exitSite x ∈ H.code.read (S.sheet 1) := z.symm ▸ a.exit_read i
  have d := disjoint_right.mp (inside_clear v a.pins a.sub) (a.exit_read i)
  have g := Open3.Tube.resolve (n := H.n) f
    (S.char_sheet (a.path x i) (first_layer (a.both _ i))) b d e u
    (a.fields_tube i) M 50 120 H.allowedSites H.price
  rw [Bath.response,o,Parity.add_zero,region_eq,region_eq,← (a.both _ i).path_card x]
  rw [← (a.both _ i).path_card x] at j
  exact Open3.Tube.ratio_eq (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm u)))
    g.1 g.2 ((a.instrument z i v h l).exp (sparse _))
      ((a.instrument z i v h r).exp (sparse _)) j

lemma high : 6 ≤ S.m := by rw [a.height_eq,height]; omega

theorem nonpositive (z : H.code = S.checks E) (i : x ∈ C) (v : S.interior T H.n x)
    (h : Affordable H M gₜ (exp (α+1))) (k : 10 ≤ α)
    (t : H.field = exp (-α)) (p : H.discount < 1) (o : H.offset = zeros S.sites)
    (q : ∀ y, Bright (H.price y)) (w : ∀ W ⊆ S.sites, ∀ s, Bright (M W s)) :
    H.response M (S.sheet 1) (S.tube T H.n x) ≤ 0 := by
  have l : ‖H.field‖ ≤ exp (α+1) := by
    rw [t,Complex.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    linarith
  have r : ‖H.field⁻¹‖ ≤ exp (α+1) := by
    rw [norm_inv,t,Complex.norm_of_nonneg (exp_pos _).le,← exp_neg,exp_le_exp]
    linarith
  have s := a.variation_bound z i v h l r
  have b := a.reality z i v h l r (by rw [t,Complex.conj_ofReal]) q w
  have f := Open3.Tube.real_sign k (le_trans (by decide : 1 ≤ 6) a.high) s b
  rw [← t] at f
  have j : H.field ≠ 0 := t.symm ▸ Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  rw [a.contrast z i v h l r j p o f.1]
  exact f.2

end Tracks
end Slab
end Gibbs.Open3
