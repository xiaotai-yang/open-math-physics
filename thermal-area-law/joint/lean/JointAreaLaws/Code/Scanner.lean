import JointAreaLaws.Code.Prefix

/-! Scanning self-delimiting fields. A saved field is reversed and each bit is tagged, so it can be restored with one pass. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {P Q : Script} {u v w : Word} {m n : ℕ} {l r : Bool} {I J : Type}

def tag (x : Word) : Word := x.flatMap fun b => [true,b]
def saved (l : Bool) (x y : Word) := if l then tag x.reverse ++ y else y

theorem saved_append (l : Bool) (x y z : Word) :
    saved l (x++y) z = saved l y (saved l x z) := by cases l <;> simp [saved,tag]
@[simp] theorem empty_save (l : Bool) (z : Word) : saved l [] z = z := by simp [saved,tag]

def Grab (P : Script) (l r : Bool) (x : Word) (n : ℕ) :=
  ∀ a b c d,Steps P (state (x++a) b c d) (state a (saved l x b) (saved r x c) d) n

theorem Grab.mono (h : Grab P l r w m) (hm : m ≤ n) : Grab P l r w n :=
  fun _ _ _ _ => (h _ _ _ _).mono hm

theorem Grab.append (h : Grab P l r u m) (g : Grab Q l r v n) :
    Grab (P ;;ₛ Q) l r (u++v) (m+n) := by
  intro a b c d
  rw [List.append_assoc,saved_append,saved_append]
  exact (h (v++a) b c d).seq (g a _ _ d)

theorem Grab.erase (h : Grab P false false w n) : Prefix P w [] n :=
  fun _ _ _ _ => h _ _ _ _

def write (p b : Bool) : Action := if p then .push b else .keep

def take (l r : Bool) : Script :=
  single (fun x => bank .pop (write l (peek x)) (write r (peek x)) .keep) ;;ₛ
  single (fun _ => bank .keep (write l true) (write r true) .keep)

theorem grab_bit (l r b : Bool) : Grab (take l r) l r [b] 2 := by
  intro u v w t
  unfold take
  have h₁ := instruction (fun x => bank .pop (write l (peek x)) (write r (peek x)) .keep) (b::u) v w t
  have h₂ := instruction (fun _ => bank .keep (write l true) (write r true) .keep)
    u ((write l b).apply v) ((write r b).apply w) t
  have he := h₁.seq h₂
  cases l <;> cases r <;> exact he

def Scannable (x : I → Word) :=
  ∀ l r, ∃ (P : Script) (k : ℕ),∀ i,Grab P l r (x i) (k*((x i).length+1))

variable {X Y : I → Word}

theorem Scannable.reindex (h : Scannable X) (f : J → I) : Scannable (fun j => X (f j)) :=
  fun l r => let ⟨P,k,hP⟩ := h l r;⟨P,k,fun _ => hP _⟩

theorem Scannable.append (h : Scannable X) (g : Scannable Y) :
    Scannable (fun i => X i ++ Y i) := by
  intro l r
  obtain ⟨P,k,hP⟩ := h l r
  obtain ⟨Q,t,hQ⟩ := g l r
  refine ⟨P ;;ₛ Q,k+t,fun i => ((hP i).append (hQ i)).mono ?_⟩
  rw [List.length_append,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem scannable_bit (b : I → Bool) : Scannable (fun i => [b i]) :=
  fun l r => ⟨_,1,fun i => grab_bit l r (b i)⟩

theorem scannable_empty (I : Type) : Scannable (fun _ : I => []) := by
  intro l r
  refine ⟨nil,1,?_⟩
  intro i a b c d
  rw [empty_save,empty_save]
  exact Prefix.identity [] a b c d

def sequence (f : I → Word) : List I → Word
  | [] => [false]
  | x::xs => true :: f x ++ sequence f xs

def listScan (l r : Bool) (P : Script) :=
  loop peek (take l r ;;ₛ P) ;;ₛ take l r

theorem scan_list {f : I → Word} {P : Script} {k : ℕ}
    (h : ∀ i,Grab P l r (f i) (k*((f i).length+1))) (L : List I) :
    Grab (listScan l r P) l r (sequence f L) ((k+4)*(sequence f L).length+1) := by
  have hl (L : List I) : ∃ x : Word, sequence f L = x ++ [false] ∧
      ∀ a b c d,Steps (loop peek (take l r ;;ₛ P)) (state (x++false::a) b c d)
        (state (false::a) (saved l x b) (saved r x c) d) ((k+4)*x.length+1) := by
    induction L with
    | nil =>
      refine ⟨[],rfl,?_⟩
      intro a b c d;rw [empty_save,empty_save,List.length_nil,Nat.mul_zero]
      exact (stop _ (test := peek) rfl).bounded
    | cons i L ih =>
      obtain ⟨x,hx,hg⟩ := ih
      refine ⟨([true]++f i)++x,by simp [sequence,hx],?_⟩
      intro a b c d
      rw [List.append_assoc,saved_append l _ x,saved_append r _ x,List.length_append,List.length_append,
        List.length_singleton]
      have hh := (grab_bit l r true).append (h i)
      refine ((hh (x++false::a) b c d).again (test := peek) rfl (hg _ _ _ _)).mono ?_
      simp only [Nat.add_mul,Nat.mul_add];omega
  obtain ⟨x,hx,hg⟩ := hl L
  rw [hx]
  intro a b c d
  rw [List.append_assoc,saved_append,saved_append]
  refine ((hg a b c d).seq (grab_bit l r false a _ _ d)).mono ?_
  rw [List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one];omega

theorem Scannable.list {f : I → Word} (h : Scannable f) : Scannable (sequence f) := by
  intro l r
  obtain ⟨P,k,hP⟩ := h l r
  exact ⟨_,k+4,fun L => (scan_list hP L).mono (by rw [Nat.mul_add,Nat.mul_one];omega)⟩


end JointAreaLaws.Code
