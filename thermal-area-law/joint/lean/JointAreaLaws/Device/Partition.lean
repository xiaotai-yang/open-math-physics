import JointAreaLaws.Device.SoftPrice
import JointAreaLaws.Decode.Extra

/-! Separate the data read by the square from the other registers,
clock symbols and work bits. The latter have a distinguished default. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Equiv Tree Clock
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

abbrev Row (m n : ℕ) := Fin (n+1) → Record m
abbrev Rows (R : Type) (m n : ℕ) := R → Row m n
abbrev Fringe (R : Type) (m : ℕ) := R × Option (Node m)
abbrev Kit (m : ℕ) := Control m × Work m
abbrev Other (R : Type) (m n : ℕ) := (Fringe R m → Record m) × (Joint R m n → Kit m)

variable {R : Type} {m n : ℕ}

def separate (R : Type) (m n : ℕ) : Raw R m n ≃ Rows R m n × Other R m n where
  toFun z := (bank z.2.1,fun i => z.2.1 (i.1,.inr i.2),fun j => (z.1 j,z.2.2 j))
  invFun a :=
    (fun e => (a.2.2 e).1,
     fun i => Sum.elim (a.1 i.1) (fun u => a.2.1 (i.1,u)) i.2,
     fun e => (a.2.2 e).2)
  right_inv _ := rfl
  left_inv z := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    rcases i with ⟨r,i|u⟩ <;> rfl

def standby (m : ℕ) : Kit m := (idle m,clean m)

def unoccupied (s : Other R m n) (i : Fringe R m) := s.1 i = empty m

variable [Fintype R] [DecidableEq R]

def tax (R : Type) [Fintype R] (m n : ℕ) (h : ℝ) :=
  Fintype.card (Fringe R m)*(Fintype.card (Record m):ℝ)*exp (-h) +
  Fintype.card (Joint R m n)*(Fintype.card (Kit m):ℝ)*exp (-h)

def auxCharge (h : ℝ) (s : Other R m n) :=
  Decode.sparseCost _ (empty m) h s.1 + Decode.sparseCost _ (standby m) h s.2

theorem aux_total (R : Type) [Fintype R] [DecidableEq R] (m n : ℕ) (h : ℝ) :
    ∑ s : Other R m n,exp (-auxCharge h s) ≤ exp (tax R m n h) :=
  Decode.product_sum (Decode.sparse_sum _ _ _) (Decode.sparse_sum _ _ _)

omit [DecidableEq R] in
theorem count_fringe (z : Raw R m n) (h : ℝ) :
    Decode.sparseCost _ (empty m) h ((separate R m n z).2.1) = h*extra (alphabet m) z.2.1 := by
  unfold Decode.sparseCost extra away
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_option,mul_add,mul_sum]
  apply congrArg₂ (·+·)
  · change (if z.2.1 (r,port m n) = (alphabet m).blank then (0:ℝ) else h) = _
    split <;> simp
  refine sum_congr rfl fun i _ => ?_
  change (if z.2.1 (r,external i) = (alphabet m).blank then (0:ℝ) else h) = _
  split <;> simp

omit [DecidableEq R] in
theorem count_kit (z : Raw R m n) (h : ℝ) :
    Decode.sparseCost _ (standby m) h ((separate R m n z).2.2) = h*waste z := by
  rw [waste,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : ((separate R m n z).2.2 i = standby m) ↔ cold i z := by
    change ((z.1 i,z.2.2 i) = (idle m,clean m)) ↔ _
    rw [Prod.mk.injEq];rfl
  unfold Decode.vanish
  simp only [he,mul_ite,mul_one,mul_zero]

omit [DecidableEq R] in
theorem aux_eq (z : Raw R m n) (h : ℝ) : auxCharge h (separate R m n z).2 = h*number z := by
  rw [auxCharge,count_fringe,count_kit,number,mul_add]

theorem out_eq (z : Raw R m n) (h : ℝ) :
    auxCharge h (separate R m n (encode R m n z)).2 = h*numberOut z := by
  rw [aux_eq,number,numberOut]
  have he : waste (encode R m n z) = waste z := by simp only [waste,cold_iff]
  rw [he]; rfl

def observe (z : Raw R m n) : Address R m → Bool := Tree.read (alphabet m) z.2.1

def group (R : Type) (m : ℕ) : (Address R m → Bool) ≃ (R → Key m → Bool) where
  toFun x r i := x (r,i)
  invFun f a := f a.1 a.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] [DecidableEq R] in
theorem observe_surj (h : 2^m ≤ n+1) : Function.Surjective (observe (R := R) (m := m) (n := n)) := by
  let i : Key m ↪ Fin (n+1) :=
    Function.Embedding.nonempty_of_card_le (by rw [key_card,Fintype.card_fin];exact h) |>.some
  intro q
  exact ⟨(fun _ => idle m,seed (alphabet m) i q,zeroWork _ _ _),seed_read _ _ _⟩

def unitCost (m n : ℕ) := Core.fee (Fin (n+1)) (Record m)

def reference (R : Type) [Fintype R] [DecidableEq R] {m n : ℕ} (K : Op (Row m n)) :=
  onFactor (separate R m n) (∑ i : R, Lower.oneFactor i K)

def surcharge (h : ℝ) (z : Raw R m n) :=
  unitCost m n * lost (alphabet m) z.2.1 + h*number z

theorem with_aux (R : Type) [Fintype R] [DecidableEq R] {K : Op (Row m n)} {α : ℝ}
    (hk : Decode.conditionalHeat (alphabet m).occupied K (Core.penalty (alphabet m)) α)
    (h : ℝ) :
    Decode.conditionalHeat observe (reference R K) (surcharge h)
      (Fintype.card R * α + tax R m n h) := by
  have hh := Decode.heat_extra (separate R m n) (group R m) (Core.conditional_parallel R hk)
    (auxCharge h) (aux_total R m n h) observe (fun z => rfl)
  have he (z : Raw R m n) :
      Core.total R (Core.penalty (alphabet m)) (separate R m n z).1 +
        auxCharge h (separate R m n z).2 = surcharge h z := by
    rw [aux_eq,surcharge,lost,mul_sum,Core.total]
    rfl
  simp_rw [he] at hh
  exact hh

end JointAreaLaws.Device
