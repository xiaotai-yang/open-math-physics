import JointAreaLaws.Code.Format

/-! Uniformly computing typed values over an indexed family of inputs. Reindexing is used for branches and dependent local bounds. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
structure Context (I : Type) where
  r : I → ℕ
  data : I → Word
  scan : Scannable data
  small : Fits r data

variable {I J A B : Type} [Format A] [Format B]

def Context.encoded (r : I → ℕ) (f : I → A) (h : Size r f) : Context I :=
  ⟨r,_,scanner f,h⟩

def Context.pull (C : Context I) (f : J → I) : Context J :=
  ⟨_,_,C.scan.reindex f,C.small.reindex f⟩
def Context.restrict (C : Context I) (p : I → Prop) := C.pull (@Subtype.val I p)

def Calc (C : Context I) (f : I → A) := Executes C.r C.data fun i => bits (f i)

namespace Calc
variable {C : Context I} {f : I → A} {g : I → B} {r : I → ℕ}

theorem input (h : Size r f) : Calc (Context.encoded r f h) f := Executes.refl _ _
theorem size (h : Calc C f) : Size C.r f := Executes.fits h C.small

theorem pull (h : Calc C f) (u : J → I) : Calc (C.pull u) (fun j => f (u j)) :=
  Executes.reindex h u

theorem restrict (h : Calc C f) (p : I → Prop) :
    Calc (C.restrict p) (fun j => f j.val) := h.pull _

theorem congr {g' : I → A} (h : Calc C f) (he : ∀ i, f i = g' i) : Calc C g' := by
  rwa [← funext he]

theorem recode (h : Calc C f) (he : ∀ i,bits (f i) = bits (g i)) : Calc C g := by
  unfold Calc;rw [← funext he];exact h

theorem const (C : Context I) (a : A) : Calc C (fun _ => a) :=
  (Executes.erase C.scan C.small).trans (Executes.const C.r _)

theorem pair (h : Calc C f) (k : Calc C g) : Calc C (fun i => (f i,g i)) :=
  Executes.pair h k C.scan C.small (scanner f)

theorem fst {p : I → A × B} (h : Calc C p) : Calc C fun i => (p i).1 := by
  have hg := (Executes.erase (scanner (fun i => (p i).2)) (h.size.snd)).under
    (scanner (fun i => (p i).1)) h.size.fst
  simp only [List.append_nil] at hg
  exact Executes.trans h hg

theorem snd {p : I → A × B} (h : Calc C p) : Calc C fun i => (p i).2 :=
  Executes.trans h ((Executes.erase (scanner (fun i => (p i).1)) h.size.fst).suffix _)

theorem apply (h : Calc C f) {g : I → B}
    (q : Executes C.r (fun i => bits (f i)) (fun i => bits (g i))) : Calc C g :=
  Executes.trans h q

theorem bind (h : Calc C f) {g : I → B}
    (q : Calc (Context.encoded C.r f h.size) g) : Calc C g := h.apply q

theorem cases {b : I → Bool} (h : Calc C b) (f : I → A)
    (ht : Calc (C.restrict (fun i => b i = true)) (fun i => f i.val))
    (hf : Calc (C.restrict (fun i => b i ≠ true)) (fun i => f i.val)) :
    Calc C f := by
  obtain ⟨P,t,⟨p,hp⟩,ht⟩ := ht
  obtain ⟨Q,u,⟨q,hq⟩,hf⟩ := hf
  have hh := Executes.pair h (Executes.refl C.r C.data) C.scan C.small (scanner b)
  refine Executes.trans hh ⟨branch peek (pop ;;ₛ P) (pop ;;ₛ Q),fun i =>
    1+(C.r i+2)^(p+q)+1,?_,?_⟩
  · exact ((Small.const _ 1).add (Small.pow ((Small.bound C.r).add_right 2) (p+q))).add_right 1
  intro i
  change Prefix _ (b i :: C.data i) _ _
  by_cases he : b i = true
  · rw [he]
    exact ((ht ⟨i,he⟩).whenTrue Q).mono (by
      have hu : t ⟨i,he⟩ ≤ (C.r i+2)^(p+q) := (hp _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.succ_le_succ (Nat.add_le_add_left hu _))
  rw [Bool.eq_false_iff.mpr he]
  exact ((hf ⟨i,he⟩).whenFalse P).mono (by
    have hu : u ⟨i,he⟩ ≤ (C.r i+2)^(p+q) := (hq _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.succ_le_succ (Nat.add_le_add_left hu _))

theorem ite {b : I → Bool} (h : Calc C b) (ht : Calc C f) {g : I → A} (hf : Calc C g) :
    Calc C (fun i => if b i then f i else g i) :=
  h.cases _ ((ht.restrict _).congr fun i => by rw [if_pos i.property])
    ((hf.restrict _).congr fun i => by rw [if_neg i.property])

theorem cons (h : Calc C f) {L : I → List A} (k : Calc C L) : Calc C fun i => f i::L i :=
  ((const C true).pair (h.pair k)).recode (by intro;rfl)

end Calc


end JointAreaLaws.Code
