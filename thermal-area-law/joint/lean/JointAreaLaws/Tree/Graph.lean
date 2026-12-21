import JointAreaLaws.Tree.Levels

/-! One column consists of a path, a buffer vertex and the binary tree.
The core-to-buffer edge uses the strong physical rate so that every
clock meeting an internal core edge also has that rate. -/
noncomputable section
namespace JointAreaLaws.Tree
open Finset

abbrev Vertex (m n : ℕ) := Fin (n+1) ⊕ Option (Node m)
abbrev Edge (m n : ℕ) := Fin n ⊕ Unit ⊕ Unit ⊕ Branch m

variable {m n : ℕ}

def storage (i : Fin (n+1)) : Vertex m n := .inl i
def port (m n : ℕ) : Vertex m n := .inr none
def external (v : Node m) : Vertex m n := .inr (some v)
def aisle (e : Fin n) : Edge m n := .inl e
def last (m n : ℕ) : Edge m n := .inr (.inl ())
def entry (m n : ℕ) : Edge m n := .inr (.inr (.inl ()))
def link (e : Branch m) : Edge m n := .inr (.inr (.inr e))

def src : Edge m n → Vertex m n
  | .inl e => storage e.castSucc
  | .inr (.inl _) => storage (Fin.last n)
  | .inr (.inr (.inl _)) => port m n
  | .inr (.inr (.inr e)) => external (parent e)

def dst : Edge m n → Vertex m n
  | .inl e => storage e.succ
  | .inr (.inl _) => port m n
  | .inr (.inr (.inl _)) => external (root m)
  | .inr (.inr (.inr e)) => external (child e)

theorem vert_cases (v : Vertex m n) :
    (∃ i, v = storage i) ∨ v = port m n ∨ ∃ u, v = external u := by
  rcases v with i|(_|u)
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr ⟨_,rfl⟩)

theorem edge_cases (e : Edge m n) :
    (∃ i, e = aisle i) ∨ e = last m n ∨ e = entry m n ∨ ∃ u, e = link u := by
  rcases e with i|(_|(_|u))
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr ⟨_,rfl⟩))

theorem external_inj : Function.Injective (external (m := m) (n := n)) :=
  fun _ _ h => Option.some.inj (Sum.inr.inj h)

theorem no_loop (e : Edge m n) : src e ≠ dst e := by
  rcases e with i|(_|(_|u))
  · intro he
    have h : i.castSucc = i.succ := Sum.inl.inj he
    have h' := congrArg Fin.val h;simp at h'
  · exact fun h => by cases h
  · exact fun h => by cases h
  intro h
  have he : parent u = child u := external_inj h
  have := congrArg depth he;simp at this

theorem dst_inj : Function.Injective (dst (m := m) (n := n)) := by
  rintro (i|(_|(_|u))) (j|(_|(_|v))) h <;>
    simp only [dst,storage,external,port,Sum.inl.injEq,Sum.inr.injEq,Option.some.injEq,
      Fin.succ_inj] at h ⊢ <;> first | contradiction | rfl | assumption | skip
  · exact (child_ne_root v h.symm).elim
  · exact (child_ne_root u h).elim
  exact child_inj h

def lane : Edge m n → Bool
  | .inr (.inr (.inr u)) => color u
  | _ => false

theorem src_inj {e f : Edge m n} (h : src e = src f) (hl : lane e = lane f) : e = f := by
  rcases e with i|(_|(_|u)) <;> rcases f with j|(_|(_|v)) <;>
    simp only [src,storage,external,port,Sum.inl.injEq,Sum.inr.injEq,Option.some.injEq,
      Fin.castSucc_inj] at h ⊢ <;> first | contradiction | rfl | assumption | skip
  · have := congrArg Fin.val h;simp at this;omega
  · have := congrArg Fin.val h;simp at this;omega
  exact parent_inj h hl

def weightAt : Vertex m n → ℝ
  | .inr (some u) => weight u
  | _ => 1

theorem at_pos (v : Vertex m n) : 0 < weightAt v := by
  rcases v with i|(_|u) <;> first | exact zero_lt_one | exact weight_pos u

def relative (e : Edge m n) := weightAt (dst e) / weightAt (src e)

def splitEdge : Edge m n → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

theorem relative_eq (e : Edge m n) :
    relative e = if splitEdge e then 2 else 1 := by
  rcases e with i|(_|(_|u))
  · simp [relative,src,dst,storage,weightAt,splitEdge]
  · simp [relative,src,dst,port,storage,weightAt,splitEdge]
  · simp [relative,src,dst,port,external,weightAt,splitEdge]
  simp [relative,src,dst,external,weightAt,splitEdge,weight_child]
  field_simp [(weight_pos _).ne']

def allowed (v : Vertex m n) (i : Key m) : Prop :=
  match v with
  | .inr (some u) => belongs u i
  | _ => True

instance (v : Vertex m n) (i) : Decidable (allowed v i) := by
  rcases v with j|(_|u) <;> simp only [allowed] <;> infer_instance

def activeSet (v : Vertex m n) := univ.filter (allowed v)

theorem capacity (v : Vertex m n) :
    weightAt v * (activeSet v).card ≤ (2:ℝ)^m := by
  rcases v with j|(_|u)
  · simp only [weightAt,one_mul]
    exact_mod_cast (card_le_univ _).trans_eq (key_card m)
  · simp only [weightAt,one_mul]
    exact_mod_cast (card_le_univ _).trans_eq (key_card m)
  change weight u * (sector u).card ≤ _
  rw [mul_comm,weight]
  exact_mod_cast sector_card u

theorem count_vertices (m n : ℕ) :
    Fintype.card (Vertex m n) = (n+1) + 2^(m+1) := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_option,count_nodes]

theorem sum_vertices {G : Type} [AddCommMonoid G] (f : Vertex m n → G) :
    ∑ v,f v = (∑ i,f (storage i)) + (f (port m n) + ∑ j, f (external j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option];rfl

theorem sum_edges {G : Type} [AddCommMonoid G] (f : Edge m n → G) :
    ∑ e,f e = (∑ i,f (aisle i)) + (f (last m n) + (f (entry m n) + ∑ j,f (link j))) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  rfl

end JointAreaLaws.Tree
