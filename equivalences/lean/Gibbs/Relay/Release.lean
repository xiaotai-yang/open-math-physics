import Gibbs.Relay.Shares

/-! # A released side cancels any test residual -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}
variable {a c : Assignment} {i j : Row} {s : Source} {t : Test}

def guard : Source → Prop
  | .inl _ => False
  | .inr _ => True

def lifted (g : Gate) (s : Supply) (p : Dir) (j : Share) : Assignment
  | .inl (q,i) => s q i
  | .inr (q,t,k) => if q = p ∧ k = j then condition g (entries s) t else 0

lemma same (e : ∀ p i j, a (data p i j) = c (data p i j)) (t : Test) :
    condition g a t = condition g c t := by
  have u (i) : signal g a i = signal g c i := by
    funext p
    simp only [signal,e]
  rcases t with ⟨_,_,_⟩|⟨_,_⟩ <;> simp only [condition,u]

lemma lifted_check (g : Gate) (s : Supply) (p : Dir) (j : Share) (t : Test) :
    check g (lifted g s p j) t = 0 := by
  rw [check,same (a := lifted g s p j) (c := entries s) (fun _ _ _ => rfl)]
  have e (q : Dir) : ∑ k, lifted g s p j (guardPin q t k) =
      if q = p then condition g (entries s) t else 0 := by
    by_cases h : q = p <;> simp [lifted,guardPin,h]
  rw [correction]
  simp only [e,sum_ite_eq',mem_univ,if_true,double]

lemma entries_check {s : Supply} (w : words g s u) (t : Test) : check g (entries s) t = 0 := by
  rw [check,w.test]
  simp [correction,guardPin,entries]

def slot : Source → Share
  | .inl (_,_,j) => j
  | .inr (_,_,j) => j

def Ready (g : Gate) (w : Supply) (release : Dir → Prop) (M : Finset Source) (a : Assignment) :=
  (∀ t, check g a t = 0) ∧
  (∀ p i j, a (data p i j) = w p (i,j)) ∧
  (∀ s, guard s → ¬release (fromSide s) → a s = 0) ∧
  (∀ s ∈ M, used g s → a s = 0)

lemma supply {s : Supply} {R : Dir → Prop} {M : Finset Source}
    (r : (∃ u, words g s u) ∨ ∃ p, R p) (o : M.card < 64)
    (m : ∀ p, g.live p → ∀ i j, data p i j ∈ M → s p (i,j) = 0) :
    ∃ a, Ready g s R M a := by
  rcases r with ⟨u,b⟩|⟨p,h⟩
  · refine ⟨entries s,entries_check b,fun _ _ _ => rfl,?_,?_⟩
    · rintro (z|z) k _; exact k.elim; rfl
    · rintro (⟨q,i,j⟩|z) k l
      · exact m q l i j k
      · rfl
  obtain ⟨j,z⟩ := share_free ((card_image_le (f := slot)).trans_lt o)
  refine ⟨lifted g s p j,lifted_check _ _ _ _,fun _ _ _ => rfl,?_,?_⟩
  · rintro (w|⟨q,t,k⟩) l n
    · exact l.elim
    · have w : q ≠ p := fun y => n (show R q from y.symm ▸ h)
      exact if_neg (fun y => w y.1)
  · rintro (⟨q,i,k⟩|⟨q,t,k⟩) v l
    · exact m q l i k v
    · exact if_neg (fun y => z (mem_image.mpr ⟨_,v,y.2⟩))


end Gibbs.Relay
