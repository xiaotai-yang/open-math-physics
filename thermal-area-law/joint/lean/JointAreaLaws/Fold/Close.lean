import JointAreaLaws.Fold.Caps

/-! Uniformly closing the last bond, including the single-site self-edge. Empty inputs give the zero block and are excluded by the global accuracy theorem. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I H A : Type} [Format A] {X J : I → Type} [∀ i,Fintype (J i)]
    {C : Context I} {D : Context H} {f : H → I}
    {a : ∀ i,X i → A} {e : ∀ i,Code.Order (J i)} {p r n : I → ℕ}
    {W : ∀ i,X i → X i → Block (J i)}
variable {s : ∀ i,Summary (X i) (J i)}

theorem nil_packed (hw : Width C J) (e : ∀ i,Code.Order (J i)) :
    Packed C e (fun i => nilBlock (J i)) :=
  (Calc.const _ (0:ℤ)).pair (hw.matrix hw e e (fun _ => 0 : ∀ i,Matrix (J i) (J i) Digit)
    fun _ _ _ _ _ _ _ _ => Calc.const _ (0:Digit))

theorem getD {s : ∀ i,Option (Block (J i))} (hw : Width C J)
    (h : Saved C (keeps e) s) :
    Packed C e (fun i => (s i).getD (nilBlock (J i))) := by
  apply Saved.cases h
  · intro H D f he hz
    have hh := nil_packed (hw.pull he) (fun j => e (f j))
    exact Calc.congr hh (fun j => by dsimp only;rw [hz];rfl)
  intro H D f x he hx hc
  exact hc.congr fun j => by dsimp only;rw [hx];rfl

theorem Routine.close (h : Routine C a e p W)
    (hc : Calc C (fun i => store a e i (s i))) :
    Packed C e (fun i => product (W i) (p i) (s i)) := by
  apply getD h.hw
  apply Saved.cases (a := data a e) (u := s) hc
  · intro H D f he hx
    exact (Calc.const _ (none : Option BlockBits)).congr fun j => by dsimp only;rw [hx];rfl
  intro H D f x he hx hu
  have hb := h.link H D f (fun j => (x j).2.1) (fun j => (x j).1) he hu.snd.fst hu.fst
  let e' j := e (f j)
  have hx' : Saved D (keeps e') (fun j => (x j).2.2) := hu.snd.snd
  have hz : Saved D (keeps e') (fun j => some (W (f j) (x j).2.1 (x j).1)) := Calc.some hb
  exact Calc.congr (calc_compose (h.hw.pull he) (he.lift h.hp) hx' hz)
    fun j => by dsimp only;rw [hx];rfl

theorem single_store {x : ∀ i,X i} (hx : Calc C (fun i => a i (x i))) (e : ∀ i,Code.Order (J i)) :
    Calc C (fun i => store a e i (single (J i) (x i))) :=
  (hx.pair (hx.pair (Calc.const _ (none : Option BlockBits)))).some

theorem Routine.center (h : Routine C a e p W)
    {l r : ∀ i,List (X i)} {x : ∀ i,X i}
    (hl : Calc C (fun i => store a e i (forward (W i) (p i) (l i))))
    (hx : Calc C (fun i => a i (x i)))
    (hr : Calc C (fun i => store a e i (backward (W i) (p i) (r i)))) :
    Packed C e fun i => centered (W i) (p i) (l i) (x i) (r i) :=
  h.close (s := fun i => Fold.join (W i) (p i) (Fold.join (W i) (p i) (forward (W i) (p i) (l i))
    (single (J i) (x i))) (backward (W i) (p i) (r i)))
    (h.join (h.join (t := fun i => single (J i) (x i)) hl (single_store hx e)) hr)


end JointAreaLaws.Fold
