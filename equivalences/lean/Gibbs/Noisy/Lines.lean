import Gibbs.Noisy.Bits

/-! # Each error of a terminal bit is charged to just one cell -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
open Gibbs.Terminals
namespace Gibbs.Noisy
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}
variable {r₁ r₂ : Bits (ends k)} {I J : Finset ↥(ends k)}

lemma on_face (i : Rect 0 (length k) c) (h : tap c p = rim (length k) q x) :
    c = face (length k) q x := by
  have a : p.1 = q.1 := congrArg (fun z : Edge => z.1) h
  have e : Outer (length k) (tap c p) := by
    rw [h,Outer,rim];dsimp;split <;> simp
  have u := rim_of_outer i e
  have r := is_rim i e
  have j : cross c p.1 = x := congrArg (fun e : Edge => e.2.1) h
  have z : (if p.2 then length k else 0) = (if q.2 then length k else 0) :=
    congrArg (fun e : Edge => e.2.2) (r.symm.trans h)
  have b : p.2 = q.2 := by
    have y := len_pos k
    cases i : p.2 <;> cases v : q.2 <;> simp [i,v] at z ⊢ <;> omega
  rw [u,j,Prod.ext a b]

lemma unique (i : Rect 0 (length k) c) (h : contact k b x ∈ touched k c) :
    c = face (length k) (side b) x := by
  obtain ⟨p,_,e⟩ := mem_image.mp (mem_inter.mp h).1
  exact on_face i (pin_inj e)

theorem separates (k : ℕ) : Separate k (touched k) := by
  intro c i d j x v u
  rcases mem_union.mp (mem_inter.mp v).2 with h|h
  · obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact (unique i v).trans (unique j u).symm
  · obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact (unique i v).trans (unique j u).symm

lemma still (h : Disjoint (touched k c) ((rawCode _).read r₁)) :
    ports (field r₁) c = 0 := by
  funext p
  by_cases j : pin (tap c p) ∈ ends k
  · have v : pin (tap c p) ∈ touched k c := mem_inter.mpr
      ⟨mem_image.mpr ⟨p,mem_univ _,rfl⟩,j⟩
    have e : r₁ ⟨_,j⟩ ≠ true := fun t => disjoint_left.mp h v ((raw_read _ j).mpr t)
    rw [ports,field_at _ j,Bool.eq_false_iff.mpr e];rfl
  exact dif_neg j

end Gibbs.Noisy
