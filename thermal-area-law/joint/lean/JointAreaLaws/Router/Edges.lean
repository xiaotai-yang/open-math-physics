import JointAreaLaws.Router.Parts

/-! Separating the tree edges to be wired from the already local terms. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Arc (R : Type) (m n : ℕ) := Joint R m n × Bridge m
abbrev Weak (R : Type) (m : ℕ) := R × Tree.Branch m × Bridge m
variable {R : Type} {m n l : ℕ}

def arc (n : ℕ) (w : Weak R m) : Arc R m n := ((w.1,link w.2.1),w.2.2)
def first (a : Arc R m n) := front a.1 a.2
def second (a : Arc R m n) := back a.1 a.2
def entryPoint (n : ℕ) (w : Weak R m) := first (arc n w)
def exitPoint (n : ℕ) (w : Weak R m) := second (arc n w)
def traffic (n : ℕ) (w : Weak R m) := quota (amount n) (parent w.2.1)

def tag (a : Arc R m n) := (lane a.1.2,a.2.isLeft)

theorem arc_inj (n : ℕ) : Function.Injective (arc (R := R) (m := m) n) := by
  rintro ⟨r,u,j⟩ ⟨s,v,i⟩ h
  simp [arc,link] at h;exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

theorem first_tag (a b : Arc R m n) (hp : first a = first b) (ht : tag a = tag b) : a = b := by
  rcases a with ⟨e,i|j⟩ <;> rcases b with ⟨f,u|v⟩ <;>
    simp only [tag,Prod.mk.injEq,Sum.isLeft] at ht <;> try (obtain ⟨_,he⟩ := ht;cases he;done)
  · obtain ⟨rfl,rfl⟩ := upper_lane (e := e) (f := f) (i := i) (j := u) hp ht.1
    rfl
  obtain ⟨rfl,he⟩ := upper_lane (e := e) (f := f) (i := j.castSucc) (j := v.castSucc) hp ht.1
  rw [Fin.castSucc_injective _ he]

theorem second_tag (a b : Arc R m n) (hp : second a = second b) (ht : tag a = tag b) : a = b := by
  rcases a with ⟨e,i|j⟩ <;> rcases b with ⟨f,u|v⟩ <;>
    simp only [tag,Prod.mk.injEq,Sum.isLeft] at ht <;> try (obtain ⟨_,he⟩ := ht;cases he;done)
  · have hh : down e = down f := congrArg Prod.fst hp
    have he := down_inj hh
    subst f
    have hi := (order e.2).injective (show order e.2 i = order e.2 u from congrArg Prod.snd hp)
    rw [hi]
  obtain ⟨rfl,he⟩ := upper_lane (e := e) (f := f) (i := j.succ) (j := v.succ) hp ht.1
  rw [Fin.succ_inj.mp he]

theorem each {G : Type} [AddCommMonoid G] [Fintype R] [DecidableEq R]
    (f : Arc R m n → G) :
    (∑ e : Joint R m n,∑ i,f (e,i)) =
      (∑ a : Arc R m n,if splitEdge a.1.2 then 0 else f a) +
      ∑ w : Weak R m,f (arc n w) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := Joint R m n),
    Fintype.sum_prod_type (α₁ := R) (α₂ := Edge m n),
    Fintype.sum_prod_type (α₁ := R) (α₂ := Tree.Branch m × Bridge m),← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_edges,sum_edges,Fintype.sum_prod_type]
  simp only [aisle,last,entry,link,arc,splitEdge,if_true,Bool.false_eq_true,if_false,sum_const_zero,add_zero,add_assoc]

variable [Fintype R] [DecidableEq R]

theorem bridge_card (m : ℕ) : (Fintype.card (Bridge m):ℝ) = 2*m+1 := by simp [Bridge,Pos];ring

theorem traffic_total (R : Type) [Fintype R] [DecidableEq R] (m n : ℕ) :
    (∑ w : Weak R m,traffic n w) = (2*m+1) * branchSum R m n := by
  have he := each (fun a : Arc R m n => jamWeight a.1.2)
  have ha (a : Arc R m n) :
      (if splitEdge a.1.2 then (0:ℝ) else jamWeight a.1.2) = 0 := by cases h : splitEdge a.1.2 <;> simp [jamWeight,h]
  simp only [ha,sum_const_zero,zero_add,sum_const,card_univ,nsmul_eq_mul,bridge_card,
    ← Finset.mul_sum,jam_total] at he
  exact he.symm

variable {q : ℝ} (hq : |q| ≤ 1) (T : ℝ)

def localEdge (l : ℕ) (a : Arc R m n) : Op (System R m n l) :=
  if splitEdge a.1.2 then 0 else chunk hq T l a.1 a.2

def wireEdge (n l : ℕ) (w : Weak R m) :=
  chunk hq T l (arc n w).1 (arc n w).2

theorem edges_all (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) :
    (∑ a : Arc R m n,localEdge hq T l a) + ∑ w : Weak R m,wireEdge hq T n l w =
    (T:ℂ) • Floor.extend R m n l (combo hq R m n) +
      monitor l (fun x => 2*Device.congestion x) := by
  have ht := (each (fun a : Arc R m n => chunk hq T l a.1 a.2)).symm
  apply ht.trans
  have he (e : Joint R m n) :
      (∑ i,chunk hq T l e i) =
      ((T:ℂ) • Floor.extend R m n l ((Clock.rate e.2:ℂ) • hard e q hq)) + monitor l (jamCost e) := by
    unfold chunk
    rw [sum_add_distrib,sum_fiberwise]
    simp only [blockCharge,sum_ite_eq',mem_univ,if_true,pulse,hard,map_sum,map_smul,
      Complex.ofReal_mul,← Finset.smul_sum,smul_smul]
  simp only [he,sum_add_distrib,← Finset.smul_sum,← map_sum,monitor_sum]
  rw [combo]
  congr 2
  funext x
  rw [Device.congestion,Finset.mul_sum];rfl


end JointAreaLaws.Router
