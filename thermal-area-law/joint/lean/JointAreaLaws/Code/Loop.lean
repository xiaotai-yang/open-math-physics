import JointAreaLaws.Code.Context

/-! Iteration without unrolling the control flow. A loop body returns one bit followed by the next state, preserving the external context. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I J K A B : Type} [Format A] [Format B]

def Extension (C : Context I) (D : Context J) (f : J → I) :=
  Small D.r (fun j => C.r (f j)) ∧ Executes D.r D.data (fun j => C.data (f j))

namespace Extension
variable {C : Context I} {D : Context J} {E : Context K} {f : J → I} {g : K → J}

theorem small (h : Extension C D f) {x : I → ℕ} (hx : Small C.r x) :
    Small D.r (fun j => x (f j)) := h.1.trans (hx.reindex f)
theorem bound (h : Extension C D f) {x : I → A} (hx : Size C.r x) :
    Size D.r (fun j => x (f j)) := h.small hx
theorem lift (h : Extension C D f) {x : I → A} (hx : Calc C x) :
    Calc D (fun j => x (f j)) :=
  h.2.trans ((Executes.reindex hx f).change_size h.1)

theorem trans (h : Extension C D f) (g' : Extension D E g) : Extension C E (f ∘ g) :=
  ⟨g'.small h.1,g'.2.trans ((h.2.reindex g).change_size g'.1)⟩

theorem pull (C : Context I) (f : J → I) : Extension C (C.pull f) f :=
  ⟨Small.bound _,Executes.refl _ _⟩

end Extension

def Context.add (C : Context I) (x : I → A) (h : Size C.r x) : Context I :=
  ⟨C.r,fun i => bits (x i) ++ C.data i,(scanner _).append C.scan,Fits.append h C.small⟩

theorem Context.extendsBy (C : Context I) (x : I → A) (h : Size C.r x) : Extension C (C.add x h) id :=
  ⟨Small.bound C.r,(Executes.erase (scanner x) h).suffix C.data⟩

theorem Context.read (C : Context I) (x : I → A) (h : Size C.r x) : Calc (C.add x h) x := by
  have he := (Executes.erase C.scan C.small).under (scanner x) h
  simp only [List.append_nil] at he
  exact he

def cycleBody (P : Script) := pop ;;ₛ P
def cycle (P : Script) := push true ;;ₛ loop peek (cycleBody P) ;;ₛ pop

def token (k n : ℕ) := decide (k < n)
def next (k n : ℕ) := min (k+1) n

theorem cycle_run (P : Script) (S : ℕ → Word) (n m : ℕ)
    (h : ∀ i ≤ n,Prefix P (S i) (token i n :: S (next i n)) m) :
    Prefix (cycle P) (S 0) (S n) ((n+1)*(m+2)+3) := by
  intro a b c d
  have hv (k i : ℕ) (hi : i+k=n) :
      Steps (loop peek (cycleBody P)) (state (true::(S i++a)) b c d)
        (state (false::(S n++a)) b c d) ((k+1)*(m+2)+1) := by
    induction k generalizing i with
    | zero =>
      rw [Nat.add_zero] at hi;subst i
      have he : Steps (cycleBody P) (state (true::(S n++a)) b c d)
          (state (false::(S n++a)) b c d) (1+m) := by
        have hg := h n le_rfl a b c d
        simp [token,next] at hg
        exact (instruction (fun _ => bank .pop .keep .keep .keep) (true::(S n++a)) b c d).seq hg
      exact (he.again (test := peek) rfl (stop _ (test := peek) rfl).bounded).mono (by omega)
    | succ k ih =>
      have he : Steps (cycleBody P) (state (true::(S i++a)) b c d)
          (state (true::(S (i+1)++a)) b c d) (1+m) := by
        have hg := h i (by omega) a b c d
        rw [token,decide_eq_true (by omega),next,min_eq_left (by omega)] at hg
        exact (instruction (fun _ => bank .pop .keep .keep .keep) (true::(S i++a)) b c d).seq hg
      exact (he.again (test := peek) rfl (ih (i+1) (by omega))).mono
        (by simp only [Nat.add_mul,Nat.one_mul];omega)
  have he := hv n 0 (by omega)
  exact ((instruction (fun _ => bank (.push true) .keep .keep .keep) (S 0++a) b c d).seq
    (he.seq (instruction (fun _ => bank .pop .keep .keep .keep) _ _ _ _))).mono (by omega)

abbrev Time (n : I → ℕ) := {p : I × ℕ // p.2 ≤ n p.1}
def owner {n : I → ℕ} (p : Time n) := p.val.1
def turn {n : I → ℕ} (p : Time n) := p.val.2

theorem run_loop {r n : I → ℕ} (hn : Small r n) (S : I → ℕ → Word)
    (h : Executes (fun j : Time n => r (owner j)) (fun j => S (owner j) (turn j))
      (fun j => token (turn j) (n (owner j)) :: S (owner j) (next (turn j) (n (owner j))))) :
    Executes r (fun i => S i 0) (fun i => S i (n i)) := by
  obtain ⟨P,_,⟨k,hk⟩,hp⟩ := h
  let t (i) := (r i+2)^k
  have ht : Small r t := ⟨k,fun _ => le_rfl⟩
  refine ⟨cycle P,_,(((hn.add_right 1).mul (ht.add_right 2)).add_right 3),fun i =>
    cycle_run P (S i) (n i) (t i) ?_⟩
  exact fun j hj => (hp ⟨(i,j),hj⟩).mono (hk _)


end JointAreaLaws.Code
