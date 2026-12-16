import Gibbs.Recovery.Exponential
import Gibbs.Locality.Supported

/-! # Products of one-site Pauli matrices -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {γ : Type*} [DecidableEq γ] {Λ X Y : Finset γ} {U V A B : Op (Bits Λ)}

def Signed (A B : Op (Bits Λ)) : Prop := A*B=B*A ∨ A*B= -(B*A)

lemma Signed.symm (p : Signed A B) : Signed B A := by
  rcases p with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h];exact (_root_.neg_neg _).symm)

lemma Signed.left (p : Signed A U) (q : Signed B U) : Signed (A*B) U := by
  rcases p with p|p <;> rcases q with q|q
  · exact Or.inl (by rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,p,Matrix.mul_assoc])
  · exact Or.inr (by rw [Matrix.mul_assoc,q,mul_neg,← Matrix.mul_assoc,p,Matrix.mul_assoc])
  · exact Or.inr (by rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,p,neg_mul,Matrix.mul_assoc])
  · apply Or.inl
    rw [Matrix.mul_assoc,q,mul_neg,← Matrix.mul_assoc,p,neg_mul,Matrix.mul_assoc]
    exact _root_.neg_neg _

lemma pauli_signed (a b : Axis) :
    pauli a * pauli b = pauli b * pauli a ∨ pauli a * pauli b = -(pauli b * pauli a) := by
  by_cases e : a = b
  · exact Or.inl (by rw [e])
  right
  ext i j : 1
  fin_cases a <;> fin_cases b <;> first | contradiction |
    (cases i <;> cases j <;> simp [Matrix.mul_apply,pauli])

lemma site_signed (x y : Λ) (a b : Axis) :
    Signed (onsite Λ (x,a)) (onsite Λ (y,b)) := by
  by_cases e : x.val = y.val
  · obtain rfl := Subtype.ext e
    rcases pauli_signed a b with p|p
    · exact Or.inl (by unfold onsite;rw [← map_mul,← map_mul,p])
    · exact Or.inr (by unfold onsite;rw [← map_mul,← map_mul,p,map_neg])
  · exact Or.inl (onsite_commute e a b).eq

inductive Word {Λ : Finset γ} : Op (Bits Λ) → Prop
  | id : Word 1
  | unit (x : Λ) (a : Axis) : Word (onsite Λ (x,a))
  | mul {U V : Op (Bits Λ)} (u : Word U) (v : Word V) : Word (U*V)

lemma Word.unitary (h : Word U) : U ∈ _root_.unitary (Op (Bits Λ)) := by
  induction h with
  | id => exact one_mem _
  | unit _ _ => exact onsite_unitary _ _
  | mul _ _ u v => exact (_root_.unitary _).mul_mem u v

lemma Word.site (h : Word U) (x : Λ) (a : Axis) : Signed U (onsite Λ (x,a)) := by
  induction h with
  | id => exact Or.inl (by rw [one_mul,mul_one])
  | unit _ _ => exact site_signed _ _ _ _
  | mul _ _ p q => exact p.left q

lemma Word.signed (h : Word U) (k : Word V) : Signed U V := by
  apply Signed.symm
  induction k with
  | id => exact Or.inl (by rw [one_mul,mul_one])
  | unit x a => exact (h.site x a).symm
  | mul _ _ p q => exact p.left q

lemma disjoint_supported (u : X ⊆ Λ) (p : Supported X A) (q : Supported Y B)
    (d : Disjoint X Y) : Commute A B := by
  obtain ⟨C,rfl⟩ := Central.support p u
  exact (Central.commutes (Z := X) (A := B) (fun x hx =>
    q.off x (Finset.disjoint_left.mp d hx)) u C).symm

end Gibbs.Recovery
