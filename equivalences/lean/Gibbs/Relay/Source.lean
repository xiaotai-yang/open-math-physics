import Gibbs.Relay.Gate

/-! # Row totals and the checks that enforce a logical relation -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}

abbrev Row := Fin 64
abbrev Share := Fin 64
abbrev Index := Row × Share
abbrev PairTest := Dir × Row × Row
abbrev GateTest := Rule × Row
abbrev Test := PairTest ⊕ GateTest
abbrev Data := Dir × Index
abbrev Extra := Dir × Test × Share
abbrev Source := Data ⊕ Extra
abbrev Assignment := Source → 𝔹

def data (p : Dir) (i : Row) (j : Share) : Source := .inl (p,i,j)
def guardPin (p : Dir) (t : Test) (j : Share) : Source := .inr (p,t,j)
def compareRows (p : Dir) (i j : Row) : Test := .inl (p,i,j)
def testGate (f : Rule) (i : Row) : Test := .inr (f,i)

def fromSide : Source → Dir
  | .inl (p,_) => p
  | .inr (p,_) => p

def used (g : Gate) : Source → Prop
  | .inl (p,_) => g.live p
  | .inr _ => True

def signal (g : Gate) (a : Assignment) (i : Row) (p : Dir) :=
  if g.live p then ∑ j, a (data p i j) else 0

def condition (g : Gate) (a : Assignment) : Test → 𝔹
  | .inl (p,i,j) => signal g a i p + signal g a j p
  | .inr (f,i) => g.read (signal g a i) f

def correction (a : Assignment) (t : Test) : 𝔹 :=
  ∑ p, ∑ j, a (guardPin p t j)

def check (g : Gate) (a : Assignment) (t : Test) :=
  condition g a t + correction a t

lemma signal_add (g : Gate) (a b : Assignment) (i : Row) :
    signal g (a+b) i = signal g a i + signal g b i := by
  funext p
  by_cases h : g.live p <;> simp [signal,h,sum_add_distrib]

lemma check_add (g : Gate) (a b : Assignment) (t : Test) :
    check g (a+b) t = check g a t + check g b t := by
  have h : condition g (a+b) t = condition g a t + condition g b t := by
    rcases t with ⟨_,_,_⟩ | ⟨_,_⟩
    · simp only [condition,signal_add,Pi.add_apply]
      exact add_add_add_comm _ _ _ _
    · exact (congrArg (fun u => g.read u _) (signal_add g a b _)).trans (g.read_add _ _ _)
  simp only [check,h,correction,Pi.add_apply,sum_add_distrib]
  exact add_add_add_comm _ _ _ _

@[simp] lemma check_zero (g : Gate) (t : Test) : check g 0 t = 0 := by
  simpa using check_add g 0 0 t


end Gibbs.Relay
