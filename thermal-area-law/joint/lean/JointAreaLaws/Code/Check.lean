import JointAreaLaws.Code.Deliver
import JointAreaLaws.Code.Index

/-! Computable tests, with quantification over locally bounded index sets. The truth values are actual machine outputs. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open scoped Classical
variable {I J A : Type} [Format A] {C : Context I} {D : Context J} {f : J → I}
    {x y : I → ℕ} {P Q : I → Prop} {n : I → ℕ}

def Check (C : Context I) (P : I → Prop) := Calc C fun i => decide (P i)
namespace Check
theorem yes {b : I → Bool} (hb : Calc C b) (hf : ∀ i,b i = true ↔ P i) : Check C P :=
  hb.congr fun i => Bool.eq_iff_iff.mpr ((hf i).trans decide_eq_true_iff.symm)
theorem result (h : Check C P) [DecidablePred P] : Calc C fun i => decide (P i) := by
  unfold Check at h
  exact h.congr fun i => decide_eq_decide.mpr Iff.rfl
theorem congr (h : Check C P) (he : ∀ i,P i ↔ Q i) : Check C Q := by
  have hv : P = Q := funext fun _ => propext (he _)
  exact hv ▸ h
theorem lift (h : Check C P) (he : Extension C D f) : Check D (fun j => P (f j)) :=
  he.lift h
theorem both (h : Check C P) (g : Check C Q) : Check C fun i => P i ∧ Q i :=
  yes (h.result.and g.result) (by simp)
theorem either (h : Check C P) (g : Check C Q) : Check C fun i => P i ∨ Q i :=
  yes (h.result.or g.result) (by simp)
theorem neg (h : Check C P) : Check C fun i => ¬P i := yes h.result.not (by simp)
theorem select {a b : I → A} (h : Check C P) [DecidablePred P] (ha : Calc C a) (hb : Calc C b) :
    Calc C fun i => if P i then a i else b i :=
  (h.result.ite ha hb).congr fun _ => by simp
theorem branch {R : I → Prop} (h : Check C P) [DecidablePred P] (a : Check C Q) (b : Check C R) :
    Check C fun i => if P i then Q i else R i :=
  yes (h.select a.result b.result) (fun i => by split <;> simp)
theorem eq (h : Calc C x) (g : Calc C y) : Check C fun i => x i = y i :=
  yes (h.eq g) (by simp)
theorem lt (h : Calc C x) (g : Calc C y) : Check C fun i => x i < y i :=
  yes (h.lt g) (by simp)
theorem mem {L : I → List ℕ} (h : Calc C x) (g : Calc C L) :
    Check C fun i => x i ∈ L i := by
  have ht := g.filter (p := fun i a => decide (a=x i)) (fun _ _ _ _ he ha _ => ha.eq (he.lift h))
  apply yes ht.full
  intro i
  simp [ahead,List.filter_eq_nil_iff]
theorem all (hn : Calc C n) (hs : Small C.r n) (R : ∀ i,Fin (n i) → Prop)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : ∀ j,Fin (n (f j))),
      Extension C D f → Calc D (fun j => (k j).val) → Check D fun j => R (f j) (k j)) :
    Check C fun i => ∀ k,R i k := by
  have ht := hn.tabulate hs (fun i k => decide (R i k)) fun _ _ _ _ he hk =>
    (body _ _ _ _ he hk).result
  have hf := ht.filter (p := fun _ b => !b) (fun _ _ _ _ _ hb _ => hb.not)
  apply yes hf.full.not
  intro i
  simp [ahead,List.filter_eq_nil_iff,List.mem_ofFn]
end Check

theorem Calc.readFixed {X : Type} [Fintype X] (e : Order X) {x : I → X}
    (hx : Calc C fun i => (e (x i)).val) (F : X → A) : Calc C fun i => F (x i) :=
  (Calc.const C (table e F)).access I C id x (Extension.pull _ id) hx


end JointAreaLaws.Code
