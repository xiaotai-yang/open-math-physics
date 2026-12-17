import Gibbs.Open3.Clearing
import Gibbs.Open3.Response

/-! # Completing a clear tube in a background with arbitrary offset -/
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

lemma motion (z : H.code = S.checks E) (m : Simple M)
    (i : U ⊆ H.objects) (j : Packed (Polymer.grid id 50) U) :
    Motion S E (flat U) (shift H.code 120 U) (fun Q => H.entry M Q U) := by
  refine ⟨z ▸ large_shift i j,?_⟩
  intro Q l h v e t
  exact entry_zero l m h (z ▸ e : H.code.read v = ∅) t

lemma inside_area (h : Q ∈ book (S.tube T n x)) : Q ∈ book S.sites := by
  rw [restrict_book (Ω := S.tube T n x) (Λ := S.sites) hood_sub] at h
  exact (mem_filter.mp h).1

lemma hood_in (h : Q ∈ book (S.tube T n x)) :
    hood S.sites (area Q) 2 ⊆ hood S.sites {x} (buffer T n) :=
  fun _ j => mem_hood.mpr ⟨hood_sub j,x,mem_singleton_self _,halo_near (area_sub h) j⟩

namespace Tracks
variable (a : Tracks S E T H.n H.paths C)
include a

lemma shield (z : H.code = S.checks E) (i : U ⊆ H.objects)
    (j : Packed (Polymer.grid id 50) U) (w : clear T H.n (flat U) x)
    (k : x ∈ C) (b : S.interior T H.n x) :
    ∃ u, H.code.read u = ∅ ∧
      (Match (hood S.sites {x} (buffer T H.n)) u (shift H.code 120 U) ∨
       Match (hood S.sites {x} (buffer T H.n)) (u ⊻ S.sheet 1) (shift H.code 120 U)) := by
  have v : (S.checks E).read (shift H.code 120 U) = flat U := by
    rw [← z];exact large_shift i j
  obtain ⟨u,e,o⟩ := (a.geometry k b).classification (first_layer (a.both _ k))
    (s := shift H.code 120 U) (by rw [v];exact fun _ i t => w _ i (t.mono (by omega)))
  exact ⟨u,by rwa [z],o⟩

lemma payment (z : H.code = S.checks E) (m : Simple M)
    (r : Bath.Regular H) (p : Fits H M g.activity)
    (i : U ⊆ H.objects) (j : Packed (Polymer.grid id 50) U)
    (v : x ∈ S.chosen T H.n (flat U) C) :
    let L := ∑ Q ∈ book (S.tube T H.n x), H.entry M Q U
    L = 0 ∨ L = H.response M (S.sheet 1) (S.tube T H.n x) := by
  obtain ⟨k,w,b⟩ := mem_filter.mp v
  obtain ⟨u,e,h|h⟩ := a.shield z i j w k b
  · left
    exact sum_eq_zero fun Q f => entry_zero (inside_area f) m
      (fun _ l => clear_room w (area_sub f l)) e (h.shrink (hood_in f))
  right
  rw [response_eq r m p (Ω := S.tube T H.n x) hood_sub]
  refine sum_congr rfl fun Q f => ?_
  rw [entry,log_local (inside_area f) m (fun _ l => clear_room w (area_sub f l))
    e (h.shrink (hood_in f))]
  rfl

lemma report (z : H.code = S.checks E) (m : Simple M)
    (r : Bath.Regular H) (p : Fits H M g.activity)
    (i : U ⊆ H.objects) (j : Packed (Polymer.grid id 50) U)
    (pos : ∀ x ∈ C, 0 ≤ τ x)
    (bound : ∀ x ∈ C, S.interior T H.n x →
      H.response M (S.sheet 1) (S.tube T H.n x) ≤ τ x) :
    Account S.sites H.paths (flat U) (H.n+1) (T*(H.n+1)) (Slab.charge T)
      (fun Q => H.entry M Q U) (S.chosen T H.n (flat U) C) (S.tube T H.n) τ := by
  apply a.account (motion z m i j)
  intro x v
  obtain ⟨k,_,b⟩ := mem_filter.mp v
  rcases a.payment z m r p i j v with e|e
  · exact e.le.trans (pos _ k)
  exact e.le.trans (bound _ k b)

theorem estimate (z : H.code = S.checks E) (m : Simple M) (r : Bath.Regular H)
    (p : Fits H M g.activity) (v : Fits H.bare M g'.activity)
    (u : Tails S.sites (H.n+1) (T*(H.n+1)) g g') (c : Toll d (Slab.charge T) W)
    (i : U ⊆ H.objects) (j : Packed (Polymer.grid id 50) U)
    (pos : ∀ x ∈ C, 0 ≤ τ x)
    (bound : ∀ x ∈ C, S.interior T H.n x →
      H.response M (S.sheet 1) (S.tube T H.n x) ≤ τ x) :
    ∑ Q ∈ book S.sites, H.entry M Q U ≤
      (∑ x ∈ C, τ x) + 2*(W * (flat U).card) + 3 := by
  have h := (a.report z m r p i j pos bound).total (control r m p v U) u c
  apply h.trans
  exact add_le_add (add_le_add (sum_le_sum_of_subset_of_nonneg
    (show S.chosen T H.n (flat U) C ⊆ C from filter_subset ..) (fun _ t _ => pos _ t)) le_rfl) le_rfl

theorem peierls (z : H.code = S.checks E) (m : Simple M) (r : Bath.Regular H)
    (p : Fits H M g.activity) (v : Fits H.bare M g'.activity)
    (u : Tails S.sites (H.n+1) (T*(H.n+1)) g g') (c : Toll d (Slab.charge T) W)
    (w : 2*W+2 ≤ K/2)
    (bound : ∀ x ∈ C, S.interior T H.n x →
      H.response M (S.sheet 1) (S.tube T H.n x) ≤ 0) :
    Peierls H (short S.sites (T*(H.n+1))) (H.entry M) K := by
  intro U i j
  rcases U.eq_empty_or_nonempty with e|⟨A,f⟩
  · simp [e,entry,flat]
  obtain ⟨x,l⟩ := (object_linked (i f)).1
  have o := size_one (show (flat U).Nonempty from ⟨x,mem_flat.mpr ⟨A,f,l⟩⟩)
  have h := (a.report z m r p i j (τ := fun _ => 0) (fun _ _ => le_rfl) bound).short_sum
    (control r m p v U) u c
  rw [sum_const_zero] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) (flat U).card)])

end Tracks
end Slab
end Gibbs.Open3
