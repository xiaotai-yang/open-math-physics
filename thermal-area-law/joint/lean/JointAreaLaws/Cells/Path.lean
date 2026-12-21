import JointAreaLaws.Cells.Extra
import JointAreaLaws.Cells.Embed

/-! The Ising paths are stored as independent qubits. Lanes may cross
at a site and may even visit a site more than once. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 600000
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {D d k : ℕ} {Λ : Box D d}

abbrev Pins (n : I → ℕ) := Σ i,Fin (n i + 1)
abbrev Segment (n : I → ℕ) (i : I) := PathBits (n i)
abbrev Bundle (n : I → ℕ) := Parts (Segment n) univ

def flat (n : I → ℕ) : Bundle n ≃ (Pins n → Bool) where
  toFun w a := w ⟨a.1,mem_univ _⟩ a.2
  invFun u i j := u ⟨i.val,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure Paths (Λ : Box D d) (n : I → ℕ) (k : ℕ) where
  place : ∀ i,Fin (n i+1) → Λ.Point
  space : ∀ z,Fintype.card {a : Pins n // place a.1 a.2 = z} ≤ k
  step : ∀ i (j u : Fin (n i+1)),j.val = u.val+1 → Λ.distance (place i j) (place i u) ≤ 1

variable {n : I → ℕ}

namespace Paths
variable (P : Paths Λ n k) (e : X ≃ Λ.Config)

def extra : Extra Λ (Pins n) (Bundle n) k := ⟨flat n,fun a => P.place a.1 a.2,P.space⟩
abbrev site := P.extra.grid
abbrev pack := P.extra.join e

def pathOp (X : Type) [Fintype X] [DecidableEq X] (n : I → ℕ) (i : I) :
    Op (Segment n i) →⋆ₐ[ℂ] Op (X × Bundle n) :=
  (rightOp X (Bundle n)).comp (coordinate (Segment n) (mem_univ i))

theorem path_entry (i : I) (M : Op (Segment n i)) :
    pathOp X n i M = (1:Op X) ⊗ₖ coordinate (Segment n) (mem_univ i) M :=
  right_eq _ _

def splitAt (n : I → ℕ) (i : I) :=
  piSplitAt (⟨i,mem_univ i⟩ : ↥(univ : Finset I)) fun a => Segment n a.val

def flipping {n : I → ℕ} (i : I) (j : Fin (n i+1)) (v : Bundle n) :=
  applyOn (splitAt n i) (Spins.toggle j) v

theorem flip_read (i : I) (j : Fin (n i+1)) (v : Bundle n) (p : Pins n) :
    flat n (flipping i j v) p =
      if p = ⟨i,j⟩ then !flat n v p else flat n v p := by
  rcases p with ⟨u,l⟩
  by_cases h : u = i
  · subst u
    have he : flipping i j v ⟨i,mem_univ _⟩ = Spins.toggle j (v ⟨i,mem_univ _⟩) := by
      exact congrArg Prod.fst ((splitAt n i).apply_symm_apply (_, _))
    simp only [flat,coe_fn_mk,he]
    by_cases hl : j = l
    · subst l;rw [Spins.toggle_self,if_pos rfl]
    rw [Spins.toggle_away hl,if_neg]
    simp [Ne.symm hl]
  have hu : (⟨u,mem_univ _⟩ : ↥(univ : Finset I)) ≠ ⟨i,mem_univ _⟩ :=
    fun g => h (congrArg Subtype.val g)
  rw [if_neg (show (⟨u,l⟩:Pins n) ≠ ⟨i,j⟩ from fun g => h (congrArg Sigma.fst g))]
  have hi := congrArg Prod.snd ((splitAt n i).apply_symm_apply
    (Spins.toggle j (v ⟨i,mem_univ _⟩),(splitAt n i v).2))
  exact congrFun (congrFun hi ⟨_,hu⟩) l

theorem flip_acts (i : I) (j : Fin (n i+1)) :
    Acts (P.pack e) {P.place i j} (pathOp X n i (Spins.X j)) := by
  have he : pathOp X n i (Spins.X j) =
      mono (fun z => (z.1,flipping i j z.2)) (fun _ => 1) := by
    change rightOp X _ (onFactor (splitAt n i) (Spins.X j)) = _
    rw [Spins.X,at_mono,right_mono];rfl
  rw [he]
  apply mono_acts
  · intro x y h
    rw [Extra.agree] at h
    refine ⟨rfl,(Extra.agree _ _ _ _ _).mpr ⟨h.1,fun a ha => ?_⟩⟩
    change flat n (flipping i j x.2) a = flat n (flipping i j y.2) a
    have hx : flat n x.2 a = flat n y.2 a := h.2 a ha
    rw [flip_read,flip_read,hx]
  intro x
  apply (Extra.agree _ _ _ _ _).mpr
  refine ⟨fun _ _ => rfl,fun a ha => ?_⟩
  change flat n (flipping i j x.2) a = flat n x.2 a
  rw [flip_read,if_neg]
  rintro rfl
  exact mem_compl.mp ha (mem_singleton_self _)

theorem field_acts (i : I) (j : Fin (n i+1)) :
    Acts (P.pack e) {P.place i j} (pathOp X n i (Spins.field j)) := by
  have he : pathOp X n i (Spins.field j) =
      diagonal (fun z => bitSign (flat n z.2 ⟨i,j⟩)) := by
    change rightOp X _ (onFactor (splitAt n i) (Spins.field j)) = _
    rw [Spins.field,← mono_diag,at_mono,right_mono]
    have hu : applyOn (splitAt n i) id = id := by
      funext x;unfold applyOn;simp
    rw [hu];rfl
  rw [he]
  apply diag_acts
  intro x y h
  rw [Extra.agree] at h
  exact congrArg bitSign (h.2 ⟨i,j⟩ (mem_singleton_self _))

end Paths
end JointAreaLaws.Cells
