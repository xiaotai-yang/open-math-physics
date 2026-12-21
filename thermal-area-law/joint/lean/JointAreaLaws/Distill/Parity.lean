import JointAreaLaws.Distill.Fourier

/-! Systematic parity checks. Both sides extract a classical syndrome
by a permutation followed by a standard basis measurement. The remaining
quantum register has a known transformation of its phase label. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I J : Type} [Fintype I] [Fintype J]

def head (x : Str (I ⊕ J)) : Str I := x ∘ Sum.inl
def tailBits (x : Str (I ⊕ J)) : Str J := x ∘ Sum.inr
def pair (x : Str I) (y : Str J) : Str (I ⊕ J) := Sum.elim x y

omit [Fintype I] [Fintype J] in
theorem halves (x y : Str (I ⊕ J)) : x=y ↔ head x=head y ∧ tailBits x=tailBits y :=
  (Equiv.sumArrowEquivProdArrow I J B2).injective.eq_iff.symm.trans Prod.ext_iff

theorem chi_pair (x : Str (I ⊕ J)) (a : Str I) (b : Str J) :
    chi x (pair a b) = chi (head x) a * chi (tailBits x) b := by
  rw [chi,Fintype.sum_sum_type,sign_add];rfl

abbrev Checks (I J : Type) := I → Str J
def parity (M : Checks I J) (x : Str J) : Str I := fun i => ∑ j,M i j * x j
def dual (M : Checks I J) (x : Str I) : Str J := fun j => ∑ i,x i * M i j

omit [Fintype I] in
theorem parity_add (M : Checks I J) (x y : Str J) : parity M (x+y) = parity M x + parity M y := by
  ext1 i; simp only [parity,Pi.add_apply,mul_add,sum_add_distrib]

theorem chi_parity (M : Checks I J) (x : Str I) (y : Str J) :
    chi x (parity M y) = chi (dual M x) y := by
  simp only [chi,parity,dual,mul_sum,sum_mul,mul_assoc];rw [sum_comm]

def syndrome (M : Checks I J) (x : Str (I ⊕ J)) := head x + parity M (tailBits x)
def phase (M : Checks I J) (x : Str (I ⊕ J)) := dual M (head x) + tailBits x

omit [Fintype J] in
@[simp] theorem phase_zero (M : Checks I J) : phase M 0 = 0 := by
  ext1 j; simp [phase,dual,head,tailBits]

def wiring (M : Checks I J) : (Str I × Str J) ≃ Str (I ⊕ J) where
  toFun p := pair (p.1 + parity M p.2) p.2
  invFun x := (syndrome M x, tailBits x)
  left_inv _ := Prod.ext (add_cancel_bit _ _) rfl
  right_inv _ := halves _ _ |>.mpr ⟨add_cancel_bit _ _,rfl⟩

omit [Fintype I] in
theorem wire_eq (M : Checks I J) (p q : Str I) (x y : Str J) (u : Str (I ⊕ J)) :
    wiring M (p,x) + wiring M (q,y) = u ↔ p+q = syndrome M u ∧ x+y = tailBits u := by
  rw [halves]
  change p + parity M x + (q + parity M y) = head u ∧ x+y = _ ↔ _
  rw [add_add_add_comm,← parity_add]
  apply and_congr_left
  intro h
  rw [h,syndrome]
  exact ⟨fun e => by rw [← e,add_cancel_bit],fun e => by rw [e,add_cancel_bit]⟩

variable [DecidableEq I] [DecidableEq J]

theorem read_check (M : Checks I J) (p q : Str I) (e : Label (I ⊕ J)) :
    (Instrument.slice (wiring M)).both (Instrument.slice (wiring M)) (p,q) (bell e) =
    (if p+q=syndrome M e.1 then chi (head e.2) p else 0) •
      bell (tailBits e.1, phase M e.2) := by
  funext z
  obtain ⟨x,y⟩ := z
  change bell e (wiring M (p,x),wiring M (q,y)) = _
  simp only [bell,wire_eq,Pi.smul_apply,smul_eq_mul]
  change (if p+q=syndrome M e.1 ∧ x+y = tailBits e.1 then
    chi e.2 (pair (p+parity M x) x) else 0) = _
  rw [chi_pair,chi_add',chi_parity,phase,chi_add]
  by_cases h : p+q=syndrome M e.1 <;> by_cases ht : x+y=tailBits e.1 <;> simp [h,ht,mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem repair (u v : Str J) :
    (fun z : Label J => bell (u,v) (z.1,z.2+u)) = bell (0,v) := by
  funext z
  simp only [bell,← add_assoc,add_eq_right,add_zero_bit]

theorem check_step {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    (M : Checks I J) (S : Finset (Str (I ⊕ J))) (hM : Set.InjOn (syndrome M) ↑S)
    (G : Str J → Prop) (next : Corrects O (fun e : Label J => e.1=0 ∧ G e.2)) :
    Corrects O (fun e : Label (I ⊕ J) => e.1 ∈ S ∧ G (phase M e.2)) := by
  classical
  obtain ⟨f,hf,hg⟩ := next
  let guess := fun s => if h : ∃ u ∈ S, syndrome M u = s then tailBits h.choose else 0
  have ok (u) (hu : u ∈ S) : guess (syndrome M u) = tailBits u := by
    have h : ∃ v ∈ S, syndrome M v = syndrome M u := ⟨u,hu,rfl⟩
    rw [show guess _ = _ from dif_pos h,hM h.choose_spec.1 hu h.choose_spec.2]
  let g (p : Label I) := fun v : Wave J => f (fun z => v (z.1,z.2+guess (p.1+p.2)))
  have hh (p) : LOCC O (g p) := hf.reindex (Equiv.refl _) (Equiv.addRight _)
  refine ⟨_,LOCC.round (Instrument.slice (wiring M)) (Instrument.slice (wiring M)) g hh,?_⟩
  intro e he
  apply sum_eq_zero
  rintro ⟨p,q⟩ _
  rw [read_check]
  by_cases h : p+q=syndrome M e.1
  · apply (hh _).scaled
    unfold g
    simp only [h,ok _ he.1,repair]
    exact hg _ ⟨rfl,he.2⟩
  rw [if_neg h,zero_smul,(hh _).zero]

end JointAreaLaws.Distill
