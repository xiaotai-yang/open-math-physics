import JointAreaLaws.Merge.Tree

/-! A stack implementation of balanced recursion. The first stack holds the unread input. Two stacks hold suspended headers and results. The fourth holds return addresses. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

structure Program where
  leaf : Script
  fork : Script
  header : Script
  save : Script
  merge : Script

def dtop (u : Top) := (u 3).getD false
def pushD (b : Bool) := single fun _ => bank .keep .keep .keep (.push b)
def popD := single fun _ => bank .keep .keep .keep .pop
def call (b : Bool) := pushD b ;;ₛ pushD true ;;ₛ Code.push true ;;ₛ Code.push true
def ret := Code.push false ;;ₛ Code.push true

namespace Program
variable (P : Program)

def down := P.fork ;;ₛ mark false true ;;ₛ P.header ;;ₛ call false
def one := P.leaf ;;ₛ ret
def enter := branch peek P.down P.one
def left := popD ;;ₛ mark true false ;;ₛ P.save ;;ₛ loadC ;;ₛ call true
def right := popD ;;ₛ loadB ;;ₛ P.merge ;;ₛ ret
def up := branch dtop (popD ;;ₛ branch dtop P.right P.left) (popD ;;ₛ Code.push false)
def body := pop ;;ₛ branch peek (pop ;;ₛ P.enter) (pop ;;ₛ P.up)
def main := pushD false ;;ₛ Code.push true ;;ₛ Code.push true ;;ₛ loop peek P.body ;;ₛ pop

def Reach (x y : Store) (m : ℕ) :=
  ∀ z n,Steps (loop peek P.body) y z n → Steps (loop peek P.body) x z (m+n)

variable {P} {x y z : Store} {m n : ℕ} {a b c d u : Word}

theorem Reach.trans (h : P.Reach x y m) (g : P.Reach y z n) : P.Reach x z (m+n) := by
  intro t k ht;rw [Nat.add_assoc];exact h _ _ (g _ _ ht)
theorem Reach.mono (h : P.Reach x y m) (hm : m ≤ n) : P.Reach x y n :=
  fun _ _ ht => (h _ _ ht).mono (Nat.add_le_add_right hm _)

theorem call_steps (v : Bool) (a b c d : Word) :
    Steps (call v) (state a b c d) (state (true::true::a) b c (true::v::d)) 4 :=
  (instruction (fun _ => bank .keep .keep .keep (.push v)) a b c d).seq
    ((instruction (fun _ => bank .keep .keep .keep (.push true)) a b c (v::d)).seq
      ((Prefix.prepend true a b c (true::v::d)).seq (Prefix.prepend true _ _ _ _)))

theorem ret_steps (a b c d : Word) :
    Steps ret (state a b c d) (state (true::false::a) b c d) 2 :=
  (Prefix.prepend false a b c d).seq (Prefix.prepend true _ _ _ _)

theorem reach (h : Steps P.body (state (true::a) b c d) y m) :
    P.Reach (state (true::a) b c d) y (m+1) := by
  intro z n hz
  exact (h.again (test := peek) rfl hz).mono (by omega)

theorem entering (h : Steps P.enter (state a b c d) y m) :
    P.Reach (state (true::true::a) b c d) y (m+4) := by
  have he := (Prefix.drop true a b c d).seq h
  have hv := he.yes (pop ;;ₛ P.up) (test := peek) rfl
  exact (reach (P := P) ((Prefix.drop true (true::a) b c d).seq hv)).mono (by omega)

theorem leaving (h : Steps P.up (state a b c d) y m) :
    P.Reach (state (true::false::a) b c d) y (m+4) := by
  have he := (Prefix.drop false a b c d).seq h
  have hv := he.no (pop ;;ₛ P.enter) (test := peek) rfl
  exact (reach (P := P) ((Prefix.drop true (false::a) b c d).seq hv)).mono (by omega)

theorem first (h : Steps P.left (state a b c (false::d)) y m) :
    P.Reach (state (true::false::a) b c (true::false::d)) y (m+7) := by
  have he := h.no P.right (test := dtop) rfl
  have hv := (instruction (fun _ => bank .keep .keep .keep .pop) a b c (true::false::d)).seq he
  exact (leaving (P := P) (hv.yes _ (test := dtop) rfl)).mono (by omega)

theorem second (h : Steps P.right (state a b c (true::d)) y m) :
    P.Reach (state (true::false::a) b c (true::true::d)) y (m+7) := by
  have he := h.yes P.left (test := dtop) rfl
  have hv := (instruction (fun _ => bank .keep .keep .keep .pop) a b c (true::true::d)).seq he
  exact (leaving (P := P) (hv.yes _ (test := dtop) rfl)).mono (by omega)

theorem close (P : Program) (a b c d : Word) :
    P.Reach (state (true::false::a) b c (false::d)) (state (false::a) b c d) 7 := by
  have he := (instruction (fun _ => bank .keep .keep .keep .pop) a b c (false::d)).seq
    (Prefix.prepend false a b c d)
  exact leaving (P := P) (he.no _ (test := dtop) rfl)

theorem run {w : Word} (h : ∀ a b c d,P.Reach (state (true::true::(u++a)) b c d)
    (state (true::false::(w++a)) b c d) m) : Prefix P.main u w (m+12) := by
  intro a b c d
  have hu := (h a b c (false::d)).trans (P.close _ _ _ _)
  have hv := hu _ _ (stop _ (test := peek) rfl).bounded
  have he := (Prefix.prepend true (u++a) b c (false::d)).seq
    ((Prefix.prepend true _ _ _ _).seq (hv.seq (Prefix.drop false (w++a) b c d)))
  exact ((instruction (fun _ => bank .keep .keep .keep (.push false)) (u++a) b c d).seq he).mono
    (by omega)
end Program


end JointAreaLaws.Divide
