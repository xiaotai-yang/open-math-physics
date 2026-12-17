import Gibbs.Open3.Bias

/-! # Size and factorization of the two auxiliary gases -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
open Gluing
namespace Slab
variable {S : Slab d} {p : Site d → ℂ} {μ : ℂ} {ε : Bool}
  {M : Sensor S.sites} {q B' : ℝ} {z y : Site d} {t : ℤ} {r : ℕ}
namespace Tube
variable (u : Tube S D x z r Y)
include u

theorem bound (e : (S.rel S.F.k).edge t) (j : y ∈ (S.checks D).read (S.sheet t))
    (i : S.path x ⊆ Y) (m : hood S.sites Ω 2 ⊆ Y)
    (a : 0 < q) (w : q ≤ 1) (h : 1 ≤ B') (l : ‖μ‖ ≤ B')
    (f : ∀ x ∈ A, ‖p x‖ ≤ q) (b : Profile.Local M Ω ∅ 2)
    (v : ∀ W ⊆ Ω, ∀ s, ‖M W s‖ ≤ Open3.Tube.budget q B' 5 ^ W.card) :
    Bound (flags Ω) q
      ((bias ε (S.checks D) y (S.sheet t) R c n A (S.path x) p μ).weight M) := by
  intro U k
  let Z := relax (S.checks D) y (S.sheet t)
  let P := S.path x
  let J := selected P U
  let H := syndrome P U
  let z' := avg Z H (fun s => M (mask U) s * character J s)
  have sub := mask_sub.trans (flags_in k)
  apply bias_norm a.le f
  change ‖μ ^ J.card * z'‖ ≤ _
  by_cases g : z' = 0
  · rw [g,mul_zero,norm_zero]
    exact pow_nonneg a.le _
  have d : Reads (hood S.sites (mask U) 2) (M (mask U)) := by
    simpa only [Bicolor.window,union_empty] using b _ sub
  have o : hood S.sites (mask U) 2 ⊆ Y := by
    intro u e
    obtain ⟨k,x,i,l⟩ := mem_hood.mp e
    exact m (mem_hood.mpr ⟨k,x,sub i,l⟩)
  have b' := u.charge e j i o d (show J ⊆ P from inter_subset_right) g
  refine Open3.Tube.paid a w h l b' ?_
  apply bound_average _ _ (pow_nonneg (Open3.Tube.budget_pos 5 a h).le _)
  intro s
  rw [Complex.norm_mul,char_norm,mul_one]
  exact v _ sub _

theorem split (j : y ∈ (S.checks D).read (S.sheet t))
    (v : Ω ⊆ S.sites) (m : Small Ω (L*(n+1))) (l : Sizes 2 6 50 120 L)
    (s : 50*n + 3 < S.m) (g : Apart (120*n) Ω ((S.checks D).read (S.sheet t)))
    (f : Profile.Local M Ω ∅ 2) (b : Profile.Pair M M M Ω 50) :
    Splits loc 50 L (flags Ω)
      ((bias ε (S.checks D) y (S.sheet t) 50 120 n A (S.path x) p μ).weight M) := by
  have o : y ∉ Ω := fun k => g _ k _ j (near_self _ _)
  have h : Copies (S.checks D) S.sites 2 6 50 120 n :=
    u.pins.copies fun z _ i => S.single (i.trans_lt s) z
  have q := (relax_copies (x := y) h g).gluing l (empty_subset _) (empty_subset _)
    (by simp [Apart]) (Or.inr ⟨rfl,rfl⟩)
  exact (bias_legal v o).splits (by have := l.far; omega) q (Subset.refl _)
    (Or.inr m) f b

end Tube
end Slab
end Gibbs.Open3
