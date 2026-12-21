import JointAreaLaws.Device.Bank

/-! Physical cells of the router. Each stores two data bits, at most
two five-bit outgoing tracks, and at most one incoming lock. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

abbrev Cell (R : Type) (m n : ℕ) := Slot R m n × Pos m
abbrev Pin (R : Type) (m n : ℕ) :=
  (Cell R m n × Bool) ⊕ (Joint R m n × Pos m × Fin 5) ⊕ Joint R m n
abbrev TrackBits := Fin 5 → Bool
def track : Rune × Digit ≃ TrackBits :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    decide)

def digit : Digit ≃ (Bool → Bool) where
  toFun z b := if b then z.2 else z.1
  invFun f := (f false,f true)
  left_inv _ := rfl
  right_inv _ := by funext b;cases b <;> rfl

variable {R : Type} {m n l : ℕ}

def writeBits (z : Raw R m n) : Pin R m n → Bool
  | .inl ((v,j),b) => digit (z.2.1 v j) b
  | .inr (.inl (e,j,i)) => track ((z.1 e).1 j,z.2.2 e j) i
  | .inr (.inr e) => (z.1 e).2

def getTrack (u : Pin R m n → Bool) (e : Joint R m n) (j : Pos m) :=
  track.symm fun i => u (.inr (.inl (e,j,i)))

def bits (R : Type) (m n : ℕ) : Raw R m n ≃ (Pin R m n → Bool) where
  toFun := writeBits
  invFun u := (fun e => (fun j => (getTrack u e j).1,u (.inr (.inr e))),
    fun v j => digit.symm (fun b => u (.inl ((v,j),b))),fun e j => (getTrack u e j).2)
  left_inv z := by
    have ht (e j) : getTrack (writeBits z) e j = ((z.1 e).1 j,z.2.2 e j) :=
      track.symm_apply_apply _
    refine Prod.ext (funext fun e => Prod.ext (funext fun j => ?_) rfl)
      (Prod.ext (funext fun v => funext fun j => digit.symm_apply_apply _) (funext fun e =>
        funext fun j => ?_))
    · exact congrArg Prod.fst (ht e j)
    exact congrArg Prod.snd (ht e j)
  right_inv u := by
    funext p
    rcases p with ⟨⟨v,j⟩,b⟩|⟨e,j,i⟩|e
    · exact congrFun (digit.apply_symm_apply _) _
    · exact congrFun (track.apply_symm_apply (fun k => u (.inr (.inl (e,j,k))))) i
    rfl

def upper (e : Joint R m n) (j : Pos m) : Cell R m n := (up e,order e.2 j)
def lower (e : Joint R m n) (j : Pos m) : Cell R m n := (down e,order e.2 j)

def room : Pin R m n → Cell R m n
  | .inl (a,_) => a
  | .inr (.inl (e,j,_)) => upper e j
  | .inr (.inr e) => (down e,0)

abbrev Bin := Bool ⊕ (Bool × Fin 5) ⊕ Unit
def bin : Pin R m n → Bin
  | .inl (_,b) => .inl b
  | .inr (.inl (e,_,i)) => .inr (.inl (lane e.2,i))
  | .inr (.inr _) => .inr (.inr ())

theorem up_lane {e f : Joint R m n} (h : up e = up f) (k : lane e.2 = lane f.2) : e = f :=
  Prod.ext (Prod.mk.inj h).1 (src_inj (Prod.mk.inj h).2 k)

theorem upper_lane {e f : Joint R m n} {i j} (h : upper e i = upper f j)
    (k : lane e.2 = lane f.2) : e = f ∧ i = j := by
  have he := up_lane (congrArg Prod.fst h) k
  subst f;exact ⟨rfl,(order e.2).injective (congrArg Prod.snd h)⟩

theorem identify {p q : Pin R m n} (h : room p = room q) (k : bin p = bin q) : p = q := by
  rcases p with ⟨a,b⟩|⟨e,i,u⟩|e <;> rcases q with ⟨c,d⟩|⟨f,j,v⟩|f <;>
    simp only [room,bin,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h k ⊢ <;> try contradiction
  · exact ⟨h,k⟩
  · exact ⟨(upper_lane h k.1).1,(upper_lane h k.1).2,k.2⟩
  exact down_inj h.1

def Same (A : Cell R m n → Prop) (z w : Raw R m n) :=
  ∀ p,A (room p) → writeBits z p = writeBits w p

structure Content (A : Cell R m n → Prop) (z w : Raw R m n) : Prop where
  data : ∀ v j,A (v,j) → z.2.1 v j = w.2.1 v j
  symbol : ∀ e j,A (upper e j) → (z.1 e).1 j = (w.1 e).1 j
  work : ∀ e j,A (upper e j) → z.2.2 e j = w.2.2 e j
  lock : ∀ e,A (down e,0) → (z.1 e).2 = (w.1 e).2

theorem same_iff {A : Cell R m n → Prop} {z w : Raw R m n} : Same A z w ↔ Content A z w := by
  constructor
  · intro h
    have ht (e j) (he : A (upper e j)) :
        ((z.1 e).1 j,z.2.2 e j) = ((w.1 e).1 j,w.2.2 e j) :=
      track.injective (funext fun i => h (.inr (.inl (e,j,i))) he)
    exact ⟨fun v j hv => digit.injective (funext fun b => h (.inl ((v,j),b)) hv),
      fun e j he => congrArg Prod.fst (ht e j he),fun e j he => congrArg Prod.snd (ht e j he),
      fun e he => h (.inr (.inr e)) he⟩
  intro h p hp
  rcases p with ⟨⟨v,j⟩,b⟩|⟨e,j,i⟩|e
  · rw [writeBits,writeBits,h.data v j hp]
  · rw [writeBits,writeBits,h.symbol e j hp,h.work e j hp]
  exact h.lock e hp

end JointAreaLaws.Router
