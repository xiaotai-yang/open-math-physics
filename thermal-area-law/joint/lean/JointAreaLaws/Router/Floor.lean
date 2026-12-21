import JointAreaLaws.Router.Cut
import JointAreaLaws.Cells.Board

/-! A virtual grid carrying all data, clocks and leads. Positions of
distinct data cells and lead spins are disjoint. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev Output (R : Type) (m l : ℕ) := Address R m × Fin (l+1)
abbrev Atom (R : Type) (m n l : ℕ) := Pin R m n ⊕ Output R m l
abbrev System (R : Type) (m n l : ℕ) := Raw R m n × Bank R m l

structure Floor (R : Type) (m n l : ℕ) where
  side : Fin 2 → ℕ
  cell : Cell R m n → Site side
  lead : Output R m l → Site side
  cell_inj : Function.Injective cell
  lead_inj : Function.Injective lead
  apart : ∀ c a,cell c ≠ lead a

variable {R : Type} {m n l : ℕ}

def nodeBit (u : Tail l) (j : Fin (l+1)) : Bool := Fin.lastCases u.2 u.1 j
@[simp] theorem node_inner (u : Tail l) (j : Fin l) : nodeBit u j.castSucc = u.1 j := by
  simp [nodeBit]
@[simp] theorem node_end (u : Tail l) : nodeBit u (Fin.last l) = u.2 := by simp [nodeBit]

def outputs (R : Type) (m l : ℕ) : Bank R m l ≃ (Output R m l → Bool) where
  toFun w i := nodeBit (tailAt w i.1) i.2
  invFun v := (fun a j => v (a,j.castSucc),fun a => v (a,Fin.last l))
  left_inv _ := by simp [tailAt]
  right_inv v := by
    funext ⟨a,j⟩
    cases j using Fin.lastCases <;> simp [tailAt]

def contents (R : Type) (m n l : ℕ) : System R m n l ≃ (Atom R m n l → Bool) where
  toFun x := Sum.elim (bits _ _ _ x.1) (outputs _ _ _ x.2)
  invFun u := ((bits _ _ _).symm (u ∘ Sum.inl),(outputs _ _ _).symm (u ∘ Sum.inr))
  left_inv x := Prod.ext ((bits _ _ _).symm_apply_apply _) ((outputs _ _ _).symm_apply_apply _)
  right_inv u := by funext i;cases i <;> simp

def siteDim := 2^14
namespace Floor

variable (P : Floor R m n l)

def location : Atom R m n l → Site P.side
  | .inl p => P.cell (room p)
  | .inr i => P.lead i

def socket : Atom R m n l → Bin ⊕ Unit
  | .inl p => .inl (bin p)
  | .inr _ => .inr ()

theorem identified (i j : Atom R m n l) (h : P.location i = P.location j)
    (hs : socket i = socket j) : i = j := by
  rcases i with i|i <;> rcases j with j|j <;> try contradiction
  · exact congrArg Sum.inl (identify (P.cell_inj h) (Sum.inl.inj hs))
  exact congrArg Sum.inr (P.lead_inj h)

variable [Fintype R] [DecidableEq R]

def layout : Layout (Atom R m n l) siteDim where
  side := P.side
  loc := P.location
  space z := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ((Cells.degree P.location socket
    P.identified z).trans (by decide : Fintype.card (Bin ⊕ Unit) ≤ 14))

abbrev grid := P.layout.box
def pack : System R m n l ≃ P.grid.Config := (contents _ _ _ _).trans P.layout.pack

def observes (A : P.grid.Region) (c : Cell R m n) := P.cell c ∈ A
def covers (A : P.grid.Region) (x y : Bank R m l) :=
  ∀ a j,P.lead (a,j) ∈ A → nodeBit (tailAt x a) j = nodeBit (tailAt y a) j

theorem agree (A : P.grid.Region) (x y : System R m n l) :
    P.grid.Agree A (P.pack x) (P.pack y) ↔
    Content (P.observes A) x.1 y.1 ∧ P.covers A x.2 y.2 := by
  rw [pack,trans_apply,trans_apply,Layout.agree,← same_iff]
  constructor
  · intro h
    exact ⟨fun p hp => h (.inl p) hp,fun a j hj => h (.inr (a,j)) hj⟩
  rintro ⟨hx,hy⟩ (p|⟨a,j⟩) h
  · exact hx p h
  exact hy a j h

theorem seen_compl (A : P.grid.Region) (c) :
    P.observes Aᶜ c ↔ ¬P.observes A c := mem_compl

end Floor
end JointAreaLaws.Router
