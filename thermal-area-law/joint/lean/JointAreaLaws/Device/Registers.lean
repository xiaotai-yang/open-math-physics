import JointAreaLaws.Device.Partition

/-! The entropy estimate on a storage row lifted to the full decoded
basis. Collisions and permutations are both paid for by the clock jobs. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Tree Clock Core Lower
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ}

def adjust (r : R) (b : Row m n) (z : Raw R m n) : Raw R m n :=
  (separate R m n).symm (Function.update (bank z.2.1) r b,(separate R m n z).2)

omit [Fintype R] in
theorem adjust_bank (r : R) (b : Row m n) (z) : bank (adjust r b z).2.1 r = b :=
  by change Function.update (bank z.2.1) r b r = b; rw [Function.update_self]

omit [Fintype R] in
theorem adjusted (r : R) (e : Fin n) (z : Raw R m n) :
    adjust r (Alphabet.move e (bank z.2.1 r)) z = flip (r,aisle e) z := by
  rw [flip_val]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  change Sum.elim (Function.update (bank z.2.1) r (Alphabet.move e (bank z.2.1 r)) i.1)
    (fun j => z.2.1 (i.1,Sum.inr j)) i.2 = swapAt (r,aisle e) z.2.1 i
  rw [swapAt,exchange_at]
  rcases i with ⟨s,j|p⟩
  · change Function.update (bank z.2.1) r (Alphabet.move e (bank z.2.1 r)) s j = z.2.1 (Equiv.swap (r,Sum.inl e.castSucc) (r,Sum.inl e.succ) (s,Sum.inl j))
    by_cases hs : s = r
    · subst s
      rw [Function.update_self,Alphabet.move_at]
      simp [bank,Equiv.swap_apply_def,storage,apply_ite (fun u => ((r,Sum.inl u) : R × Vertex m n))]
    rw [Function.update_of_ne hs,Equiv.swap_apply_of_ne_of_ne (by simp [hs]) (by simp [hs])]
    rfl
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [up,aisle,src,storage]) (by simp [down,aisle,dst,storage])]
  rfl

def defaultRow (m n : ℕ) : Row m n := fun _ => empty m

def rowCharge (r : R) (K : Op (Row m n)) :=
  onFactor (separate R m n) (oneFactor r K)

def cellJob (v : Raw R m n → ℂ) (r : R) (z : Raw R m n) :=
  ∑ e : Fin n,task (r,aisle e) v z

def cellFault (z : Raw R m n) (r : R) :=
  ∑ i, if (alphabet m).faulty (bank z.2.1 r i) then (1:ℝ) else 0

theorem cellJob_eq (r : R) (v : Raw R m n → ℂ) :
    (∑ z,cellJob v r z) = ∑ e : Fin n, ∑ z,task (r,aisle e) v z := sum_comm

theorem row_form (r : R) (K : Op (Row m n)) (v : Raw R m n → ℂ) :
    form (rowCharge r K) v =
      ∑ z, pairing (v z) ((K *ᵥ (fun a => v (adjust r a z))) (bank z.2.1 r)) := by
  rw [rowCharge,Decode.factor_form]
  simp only [form_pair,oneFactor_apply]
  rw [← Equiv.sum_comp (separate R m n).symm
    (fun z => pairing (v z) ((K *ᵥ (fun a => v (adjust r a z))) (bank z.2.1 r))),
    Fintype.sum_prod_type (α₁ := Rows R m n),sum_comm]
  simp only [adjust,Equiv.apply_symm_apply]
  rfl

theorem split_row (r : R) (F : Raw R m n → ℝ) :
    ∑ z,F z =
      ∑ f : Other R m n, ∑ y : Rows R m n with y r = defaultRow m n,
        ∑ a,F ((separate R m n).symm (Function.update y r a,f)) := by
  rw [← Equiv.sum_comp (separate R m n).symm F,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun f _ => split_factor _ _ _

omit [Fintype R] in
theorem eval_slice (r : R) (y : Rows R m n) (f : Other R m n) (a b : Row m n) :
    adjust r b ((separate R m n).symm (Function.update y r a,f)) =
      (separate R m n).symm (Function.update y r b,f) := by
  rw [adjust,Equiv.apply_symm_apply]
  change (separate R m n).symm (Function.update (Function.update y r a) r b,f) = _
  rw [Function.update_idem]

omit [Fintype R] in
theorem job_slice (r : R) (y : Rows R m n) (f : Other R m n) (v : Raw R m n → ℂ)
    (e : Fin n) (a : Row m n) :
    (alphabet m).charge (fun b => v ((separate R m n).symm (Function.update y r b,f))) e a ≤
      task (r,aisle e) v ((separate R m n).symm (Function.update y r a,f)) := by
  let z := (separate R m n).symm (Function.update y r a,f)
  have hb : bank z.2.1 r = a := by change Function.update y r a r = a;rw [Function.update_self]
  have he : flip (r,aisle e) z = (separate R m n).symm (Function.update y r (Alphabet.move e a),f) := by
    rw [← adjusted,hb];exact eval_slice _ _ _ _ _
  have ht : openEdge (alphabet m) (r,aisle e) z.2.1 := Or.inl rfl
  have hd : drag (aisle (m := m) e) = 1 := by rw [drag,show ratio (aisle (m := m) e) = 1 from rfl,sqrt_one]
  change _ ≤ task _ v z
  rw [task,if_pos ht,gateCost,he,hd,Complex.ofReal_one,one_mul]
  apply add_le_add le_rfl
  split
  · rename_i h; rw [if_pos (detect (x := z.2.1) (r := r) (e := e) (by rw [hb];exact h))]
  split <;> positivity

end JointAreaLaws.Device
