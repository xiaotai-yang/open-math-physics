import JointAreaLaws.Fold.Tails

/-! Linear-time left-to-right updates with the old suffix and the newly computed prefix available at every step. -/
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
variable [∀ i,Nonempty (J i)] {T : Tape I} {x y : ∀ i,Fin (n i) → X i}

def before {J X : Type} [Fintype J] {n : ℕ} (W : X → X → Block J) (p : ℕ)
    (x : Fin n → X) (k : ℕ) := forward W p ((List.ofFn x).take k)

def after {J X : Type} [Fintype J] {n : ℕ} (W : X → X → Block J) (p : ℕ)
    (x : Fin n → X) (k : ℕ) := backward W p ((List.ofFn x).drop (k+1))

theorem before_step {J X : Type} [Fintype J] {n : ℕ} (W : X → X → Block J) (p : ℕ)
    (x : Fin n → X) (k : Fin n) :
    before W p x (k.val+1) = join W p (before W p x k) (single J (x k)) := by
  rw [before,prefix_step,forward_snoc];rfl

theorem Routine.sweep (h : Routine C a e p W) (ht : Supply C T) (hc : Caps C.r a p W)
    (hn : Size C.r n) (hx : Reads T fun i => List.ofFn (inputs a x i))
    (y : ∀ i,Fin (n i) → X i)
    (step : ∀ (H : Type) (D : Context H) (f : H → I) (k : ∀ j,Fin (n (f j))), Extension C D f →
      Calc D (fun j => (k j).val) → Calc D (fun j => a (f j) (x (f j) (k j))) →
      Calc D (fun j => store a e (f j) (before (W (f j)) (p (f j)) (y (f j)) (k j))) →
      Calc D (fun j => store a e (f j) (after (W (f j)) (p (f j)) (x (f j)) (k j))) →
      Calc D (fun j => a (f j) (y (f j) (k j)))) :
    Reads T fun i => (List.ofFn (inputs a y i),store a e i (forward (W i) (p i) (List.ofFn (y i)))) := by
  let S i k := store a e i (before (W i) (p i) (y i) k)
  have hs : Sized C.r n S :=
    (hc.reindex owner).summary (fun j => e (owner j)) (hn.reindex owner)
      (l := fun j => (List.ofFn (y (owner j))).take (turn j))
      (fun _ => forward_correct _ _ _) (fun _ => by simp)
  have hv := h.cache_reverse ht hc hn hx
  apply (ht.indexed (cache a e p W x) (inputs a y) S hv (hc.cache hn x e) hn
    ((Reads.const T (none : Packet A)).congr (fun i => by simp [S,before,store,forward])) hs ?_).congr
    (fun i => by simp [S,before,List.take_of_length_le (by simp : (List.ofFn (y i)).length ≤ n i)])
  intro H D f k he hk hl hi
  have hu := step H D f k he hk hi.fst hl hi.snd
  let v j := y (f j) (k j)
  have hh := (h.lift he).join (s := fun j => before (W (f j)) (p (f j)) (y (f j)) (k j))
    (t := fun j => single (J (f j)) (v j)) hl
    (single_store (a := fun j => a (f j)) (x := v) hu _)
  apply (hu.pair hh).congr
  intro j
  simp only [S,before_step,inputs,v];rfl

theorem Routine.final (h : Routine C a e p W) (ht : Supply C T) (hc : Caps C.r a p W)
    (hn : Size C.r n) (hx : Reads T fun i => List.ofFn (inputs a x i)) :
    Reads T fun i => Code.pack (e i) (product (W i) (p i) (forward (W i) (p i) (List.ofFn (x i)))) := by
  have hv := (h.sweep ht hc hn hx x fun _ _ _ _ _ _ hy _ _ => hy).snd
  have hb := hc.summary (u := fun i => forward (W i) (p i) (List.ofFn (x i))) e hn
    (l := fun i => List.ofFn (x i)) (fun _ => forward_correct _ _ _) fun _ => List.length_ofFn.le
  rw [ht.size] at hb
  apply ht.localize hv hb
  intro H D f he hs
  exact (h.lift he).close (s := fun j => forward (W (f j)) (p (f j)) (List.ofFn (x (f j)))) hs


end JointAreaLaws.Fold
