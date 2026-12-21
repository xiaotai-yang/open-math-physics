import JointAreaLaws.Lower.Commands

/-! The clock-dependent permutation on data and its intertwining law.
The sole nontrivial decoded gate is an exchange on exit at winding zero. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset
variable {m n : ℕ} [NeZero m]

theorem half_sq (m : ℕ) [NeZero m] : halfTurn m * halfTurn m = 1 := by
  apply Equiv.ext; intro i
  apply Fin.ext
  rw [Perm.mul_apply,halfTurn_formula,halfTurn_formula,Perm.one_apply]
  split_ifs <;> omega

namespace Cmd

theorem pulse_twist (c : Clock m) (g : Cmd m) : pulse c g = 1 ∨ twist c g = false := by
  cases g <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem frame_move (a : Access) (c : Clock m) (g : Cmd m) :
    frame (act a c g).1 (act a c g).2 =
      pulse c g * frame c.1 c.2 * (if twist c g then halfTurn m else 1) := by
  obtain ⟨p,x⟩ := c
  cases g with
  | flip i =>
    simp only [act,pulse,twist,Bool.false_eq_true,if_false,one_mul,mul_one]
    split
    · rename_i h
      rcases h with h|h
      · exact frame_first _ _ _ h
      exact frame_passive _ _ _ h
    · rfl
  | hop i =>
    simp only [act,pulse,twist,Bool.false_eq_true,if_false,mul_one]
    by_cases h : i.val+1 < reach p
    · rw [if_pos h]
      by_cases he : readBit x i.val ≠ readBit x (i.val+1)
      · rw [if_pos ⟨h,he⟩]; exact frame_hop _ _ h he
      have hi := h.trans_le (reach_le p)
      rw [if_neg (by tauto),one_mul,same_hop hi x (by
        have e := not_ne_iff.mp he
        rw [readBit,readBit,dif_pos (by omega),dif_pos hi] at e;exact e)]
    simp [h]
  | step i =>
    simp only [act,advance,pulse,twist,Bool.false_eq_true,if_false,one_mul,mul_one]
    split
    · rename_i h
      rw [swap_apply_def]
      split_ifs with ha hb
      · subst p; exact frame_activate x i h.1
      · subst p; exact (frame_activate x i h.1).symm
      · rfl
    · rfl
  | link =>
    simp only [act,connect,pulse,twist,Bool.false_eq_true,if_false,one_mul,mul_one]
    split
    · rw [swap_apply_def]
      split_ifs <;> subst_vars <;> simp only [frame_link]
    · rfl
  | exit =>
    cases p with
    | inl => simp [act,pulse,twist]
    | inr q =>
      cases h : x (endBit (2*m)) with
      | true =>
        have he := frame_exit x h q
        simp only [act,pulse,twist,turn,h,if_true,decide_eq_true_eq,one_mul]
        change _ = frame (wind q) x * _
        rw [he,mul_assoc]
        split <;> simp [half_sq]
      | false =>
        have h' : toggle (endBit (2*m)) x (endBit (2*m)) = true := by simp [toggle,h]
        have he := frame_exit _ h' (finRotate m q)
        simp only [act,pulse,twist,turn,h,Bool.false_eq_true,if_false,decide_eq_true_eq,one_mul]
        simpa only [Equiv.symm_apply_apply, show toggle (endBit (2*m)) (toggle (endBit (2*m)) x) = x
          from by simp [toggle]] using he

def swapIf (e : Fin n) (b : Bool) : Perm (Site m n) :=
  if b then atBond e (halfTurn m) else 1

def gate (e : Fin n) (b : Bool) : Perm (Data m n) :=
  if b then Equiv.arrowCongr (Equiv.swap e.castSucc e.succ) (Equiv.refl _) else 1

omit [NeZero m] in
@[simp] theorem gate_twice (e : Fin n) (b : Bool) (d : Data m n) :
    gate e b (gate e b d) = d := by
  cases b <;> ext i j <;> simp [gate]

theorem gate_value (e : Fin n) (b : Bool) (d : Data m n) (z : Site m n) :
    gate e b d z.1 z.2 = d (swapIf e b z).1 (swapIf e b z).2 := by
  cases b
  · rfl
  · simp [gate,swapIf,half_exchange]

theorem intertwine {x : World m n} (h : Legal x) (e : Fin n) (g : Cmd m) :
    wiring (g.applyAt x e) =
      atBond e (pulse (x e) g) * wiring x * swapIf e (twist (x e) g) := by
  obtain ⟨P,hx,hy,hx',hy'⟩ := wiring_split h (g.legal_move x e h) e
    (fun j he => (g.apply_other _ _ _ he).symm)
  have he : onTape (g.applyAt x e) e = atBond e (pulse (x e) g) * onTape x e *
      swapIf e (twist (x e) g) := by
    rw [onTape,apply_here,frame_move,atBond_mul,atBond_mul]
    unfold swapIf onTape
    split <;> simp
  rcases pulse_twist (x e) g with hc|hc
  · rw [hy',hx',he,hc,atBond_one,one_mul,one_mul,mul_assoc]
  · rw [hy,hx,he,hc,swapIf,if_neg (by decide),mul_one,mul_one,mul_assoc]

end Cmd

def actData (p : Perm (Site m n)) : Perm (Data m n) where
  toFun x i j := x (p.symm (i,j)).1 (p.symm (i,j)).2
  invFun x i j := x (p (i,j)).1 (p (i,j)).2
  left_inv x := by funext i j; simp
  right_inv x := by funext i j; simp

omit [NeZero m] in
@[simp] theorem actData_one : actData (1 : Perm (Site m n)) = 1 := rfl
omit [NeZero m] in
theorem actData_mul (p q : Perm (Site m n)) (d : Data m n) :
    actData (p*q) d = actData p (actData q d) := rfl

theorem actData_gate (e : Fin n) (b : Bool) (d : Data m n) :
    actData (Cmd.swapIf e b) d = Cmd.gate e b d := by
  have he : (Cmd.swapIf (m := m) e b).symm = Cmd.swapIf e b := by
    have hs : Cmd.swapIf (m := m) e b * Cmd.swapIf e b = 1 := by
      cases b <;> simp [Cmd.swapIf,← atBond_mul,half_sq]
    exact inv_eq_of_mul_eq_one_right hs
  funext i j
  rw [Cmd.gate_value e b d (i,j)]
  change d ((Cmd.swapIf e b).symm (i,j)).1 ((Cmd.swapIf e b).symm (i,j)).2 = _
  rw [he]

abbrev Logical (m n : ℕ) := Data m n × World m n

def encode (s : Logical m n) : Raw m n := (actData (wiring s.2) s.1,board s.2)

omit [NeZero m] in
theorem encode_inj : Function.Injective (encode (m := m) (n := n)) := by
  rintro ⟨d,x⟩ ⟨d',x'⟩ h
  have hx : x = x' := board_inj (congrArg Prod.snd h)
  subst x'
  exact Prod.ext ((actData (wiring x)).injective (congrArg Prod.fst h)) rfl

namespace Cmd
def move (e : Fin n) (g : Cmd m) (s : Logical m n) : Logical m n :=
  (gate e (twist (s.2 e) g) s.1,g.applyAt s.2 e)

theorem involutive (e : Fin n) (g : Cmd m) : Function.Involutive (move e g) := by
  intro s
  simp only [move,apply_here,twist_preserved,gate_twice,apply_twice]

theorem physical_data (e : Fin n) (g : Cmd m) (s : Logical m n) (h : Legal s.2) :
    (encode (move e g s)).1 = actData (atBond e (pulse (s.2 e) g)) (encode s).1 := by
  simp only [encode,move,intertwine h,actData_mul,actData_gate,gate_twice]

end Cmd
end JointAreaLaws.Lower.Tape
