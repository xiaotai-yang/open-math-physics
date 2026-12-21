import JointAreaLaws.Code.Loop

/-! An iteration principle for polynomially bounded workspaces, with all outer input fields still available during the body. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B : Type} [Format A] [Format B]
    {r n : I → ℕ} {C : Context I} {D : Context J} {x : I → A} {f : J → I}

theorem Extension.restrict (h : Extension C D f) (p : J → Prop) :
    Extension C (D.restrict p) (fun j => f j.val) := h.trans (Extension.pull D _)

theorem Calc.carry (h : Calc C x) :
    Executes C.r C.data (fun i => bits (x i) ++ C.data i) :=
  Executes.pair h (Executes.refl _ _) C.scan C.small (scanner x)

theorem Calc.update {y : I → B} (h : Size C.r x) (g : Calc (C.add x h) y) :
    Executes C.r (fun i => bits (x i) ++ C.data i) (fun i => bits (y i) ++ C.data i) := by
  have he := (C.extendsBy _ h).2
  exact Executes.pair g he (C.add x h).scan (C.add x h).small (scanner y)

def Sized (r n : I → ℕ) (S : I → ℕ → A) :=
  Size (fun j : Time n => r (owner j)) (fun j => S (owner j) (turn j))

theorem Sized.pair {S : I → ℕ → A} {T : I → ℕ → B} (h : Sized r n S) (g : Sized r n T) :
    Sized r n (fun i k => (S i k,T i k)) := Size.prod h g

theorem Sized.const (n : I → ℕ) (h : Size r x) : Sized r n (fun i _ => x i) :=
  h.reindex owner

theorem Sized.of_bound {S : I → ℕ → A} {a : I → ℕ} (ha : Small r a)
    (h : ∀ i t,t ≤ n i → (bits (S i t)).length ≤ a i) : Sized r n S :=
  (ha.reindex owner).mono fun j => h _ _ j.property

theorem Calc.loop {n : I → ℕ} (hn : Small C.r n) (S : I → ℕ → A)
    (h0 : Calc C (fun i => S i 0)) (hs : Sized C.r n S)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j ≤ n (f j)) → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => (token (k j) (n (f j)),S (f j) (next (k j) (n (f j))))) ) :
    Calc C (fun i => S i (n i)) := by
  let E := C.pull (owner (n := n))
  let F := E.add (fun j => S (owner j) (turn j)) hs
  have hf : Extension C F owner := (Extension.pull C owner).trans (E.extendsBy _ hs)
  have hx := body _ F owner turn hf (fun j => j.property) (E.read _ hs)
  have hg := Calc.update (C := E) hs hx
  let T i k := bits (S i k) ++ C.data i
  have ht : Executes C.r (fun i => T i 0) (fun i => T i (n i)) := run_loop hn T hg
  have hu := h0.carry.trans ht
  have hl : Fits C.r (fun i => bits (S i (n i))) :=
    Size.reindex hs (fun i => (⟨(i,n i),le_rfl⟩ : Time n))
  have hh := (Executes.erase C.scan C.small).under (scanner _) hl
  simp only [List.append_nil] at hh
  exact hu.trans hh

theorem Calc.while {n : I → ℕ} (hn : Small C.r n) (S : I → ℕ → A)
    (h0 : Calc C (fun i => S i 0)) (hs : Sized C.r n S)
    (test : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j ≤ n (f j)) → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => token (k j) (n (f j))))
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j < n (f j)) → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => S (f j) (k j+1))) :
    Calc C (fun i => S i (n i)) := by
  apply Calc.loop hn S h0 hs
  intro J D f k he hk hc
  have ht := test J D f k he hk hc
  refine ht.pair (ht.cases _ ?_ ?_)
  · let p := fun j => token (k j) (n (f j)) = true
    have hh (j : Subtype p) : k j.val < n (f j.val) := of_decide_eq_true j.property
    apply (step _ _ (fun j => f j.val) (fun j => k j.val) (he.restrict p) hh (hc.restrict p)).congr
    intro j;rw [next,min_eq_left (hh j)]
  apply (hc.restrict _).congr
  intro j
  have hj : ¬k j.val < n (f j.val) := fun h => j.property (decide_eq_true h)
  have hu : next (k j.val) (n (f j.val)) = k j.val := by unfold next;have := hk j.val;omega
  rw [hu]


end JointAreaLaws.Code
