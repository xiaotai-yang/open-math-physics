import JointAreaLaws.Distill.Certificate
import JointAreaLaws.Lower.Line

/-! The clock wiring can depend on the legal sector. This proof shows
that changing the visible data in one half is a local operation, even
for superpositions of clock sectors. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Finset Real
open JointAreaLaws.Distill.Slots
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536
variable {m n k : ℕ} [NeZero m]

variable {A : (chain m n).Region} {S T : Finset (Fin (n+1))}

theorem move_safe (hS : reads A S) (hT : reads Aᶜ T)
    (p q : Good m n) (h : (chain m n).Agree A (code m n p) (code m n q))
    (d d' : Data m n) (hi : ∀ i ∈ S,d i=d' i)
    (ho : ∀ i,i ∉ S → i ∉ T → d i=p.2 i ∧ d' i=q.2 i) :
    (chain m n).Agree A (code m n (p.1,d)) (code m n (q.1,d')) := by
  intro x hx
  obtain ⟨z,rfl⟩ := (coord m n).surjective x
  have he := (physical_iff (encode (logical p)) (encode (logical q)) z).mp (h _ hx)
  obtain ⟨hdata,hslot⟩ := (atCell_iff _ _ _).mp he
  apply (physical_iff (encode (logical (p.1,d))) (encode (logical (q.1,d'))) z).mpr
  apply (atCell_iff _ _ _).mpr
  refine ⟨?_,hslot⟩
  let i := (wiring p.1.val).symm z
  let j := (wiring q.1.val).symm z
  have ei : wiring p.1.val i = z := Equiv.apply_symm_apply _ _
  have ej : wiring q.1.val j = z := Equiv.apply_symm_apply _ _
  change d i.1 i.2 = d' j.1 j.2
  change p.2 i.1 i.2 = q.2 j.1 j.2 at hdata
  have hsame : i.1 ∈ S ∨ j.1 ∈ S → i=j := by
    rintro (h₁|h₂)
    · apply (wiring q.1.val).injective
      rw [← (safe_wiring (hS _ h₁ i.2) h).1,ei,ej]
    apply (wiring p.1.val).injective
    rw [ei,(safe_wiring (hS _ h₂ j.2) h).1,ej]
  by_cases hs : i.1 ∈ S
  · rw [← hsame (Or.inl hs),hi _ hs]
  have ht : j.1 ∉ S := fun a => hs ((hsame (Or.inr a)).symm ▸ a)
  have h₁ : i.1 ∉ T := by
    intro hu
    have hv := (safe_wiring (p := p) (q := p) (z := i) (hT _ hu i.2)
      (fun _ _ => rfl)).2
    rw [ei] at hv
    exact mem_compl.mp hv hx
  have h₂ : j.1 ∉ T := by
    intro hu
    have hv := (safe_wiring (p := q) (q := q) (z := j) (hT _ hu j.2)
      (fun _ _ => rfl)).2
    rw [ej] at hv
    exact mem_compl.mp hv hx
  rw [(ho _ hs h₁).1,(ho _ ht h₂).2,hdata]

def sides (m n k : ℕ) [NeZero m] : Good m n ↪ LeftHalf m n k × RightHalf m n k :=
  (code m n).trans (splitCut m n k).symm.toEmbedding

theorem coherent_cut (m n k : ℕ) [NeZero m] : Layout (west n k) (east n k) (sides m n k) := by
  have hw := reads_west m n k
  have he := reads_east m n k
  refine ⟨disjoint_left.mpr ?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi hj
    have := (mem_segment.mp hi).2
    have := (mem_segment.mp hj).1
    omega
  · intro p q h i hi
    exact funext fun t => safe_read (hw _ hi t) (Box.agree_iff.mpr h)
  · intro p q h d d' hi ho
    exact Box.agree_iff.mp (move_safe hw he p q (Box.agree_iff.mpr h) d d' hi ho)
  · intro p q h i hi
    exact funext fun t => safe_read (he _ hi t) (Box.agree_out.mpr h)
  intro p q h d d' hi ho
  exact Box.agree_out.mp (move_safe he (by rw [compl_compl];exact hw)
    p q (Box.agree_out.mpr h) d d' hi ho)

end JointAreaLaws.Lower.Tape
