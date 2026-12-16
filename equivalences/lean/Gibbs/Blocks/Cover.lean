import Gibbs.Blocks.Count

/-! # An incident cover of size linear in the fine length -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

def area (N R : ℕ) := 2*(N*(15*N*1001))*(2*R+1)^2

lemma cover_size {a : ℕ} (h : 0 < s) (u : m.card ≤ a) (Λ : Region 2) (R w : ℕ) :
    (hood Λ (setOfSites m (band (refineMarks m w) s)) R).card ≤ area a R*s := by
  refine (hood_card _ _ _).trans ?_
  have e := card_image_le (s:=addresses m (band (refineMarks m w) s)) (f:=location)
  rw [address_size] at e
  have b := (band_size (refineMarks m w) h).trans
    (Nat.mul_le_mul_right _ ((bounded_marks _ _).trans (Nat.mul_le_mul_left _ u)))
  have t := e.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul u b))
  exact (Nat.mul_le_mul_right _ t).trans_eq (by unfold area; ring)

lemma Fits.final_cover (e : q.Fits Λ G E m R w) (a : E ⊆ supports Λ)
    (h : 0 < s) (l : X ∈ E\q.fine E m w s) :
    ¬Disjoint X (hood Λ (setOfSites m (band (refineMarks m w) s)) R) := by
  have k := (mem_sdiff.mp l).1
  obtain ⟨n,p⟩ := mem_supports.mp (a k)
  obtain ⟨x,b⟩ := n
  have v := located (e.mark X k) (in_band h (left_over.mp l).2)
  exact not_disjoint_iff.mpr ⟨x,b,mem_hood.mpr ⟨p b,_,v,e.support X k x b⟩⟩

end Chart

end Gibbs.Blocks
