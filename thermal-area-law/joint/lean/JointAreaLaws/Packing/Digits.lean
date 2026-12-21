import JointAreaLaws.Packing.Group

/-! A fixed alphabet for arbitrary site dimensions at most d. Each cell has an endpoint, k inner layers and an endpoint. The right cell is read in reverse spatial order. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Glyph (d : ℕ) := Fin d.factorial
abbrev Letter (d R : ℕ) := Fin R → Fin 2 → Glyph d
abbrev Cell (d R k : ℕ) := Space (Letter d R) (Letter d R) (fun _ : Fin k => Letter d R)
abbrev Panel (d R k : ℕ) := Cell d R k × Cell d R k × Cell d R k
abbrev Padded (d R k m : ℕ) := Fin m → Panel d R k

instance glyph_ne (d : ℕ) : Nonempty (Glyph d) := ⟨⟨0,Nat.factorial_pos _⟩⟩

variable {R k n m d : ℕ} {A : Type}

def layers (x : (A × A) × (Fin k → A)) : Fin (k+2) → A :=
  Fin.cons (α := fun _ => A) x.1.1 (Fin.snoc (α := fun _ => A) x.2 x.1.2)

def gather (x : Fin (k+2) → A) : (A × A) × (Fin k → A) :=
  ((x 0,x (Fin.last _)),fun r => x r.castSucc.succ)

@[simp] theorem layers_start (x : (A × A) × (Fin k → A)) : layers x 0 = x.1.1 := rfl
@[simp] theorem layers_end (x : (A × A) × (Fin k → A)) :
    layers x (Fin.last _) = x.1.2 := by
  rw [show Fin.last (k+1) = (Fin.last k).succ from rfl,layers,Fin.cons_succ,Fin.snoc_last]
@[simp] theorem layers_mid (x : (A × A) × (Fin k → A)) (i : Fin k) :
    layers x i.castSucc.succ = x.2 i := by rw [layers,Fin.cons_succ,Fin.snoc_castSucc]

@[simp] theorem gather_layers (x : (A × A) × (Fin k → A)) : gather (layers x) = x := by
  simp [gather]
@[simp] theorem layers_gather (x : Fin (k+2) → A) : layers (gather x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.lastCases ?_ (fun t => ?_) j
  · exact layers_end (gather x)
  exact layers_mid _ _

def flipAt (w : Fin 3) (a : Fin (k+2)) := if w = 2 then a.rev else a

@[simp] theorem flip_twice (w : Fin 3) (a : Fin (k+2)) : flipAt w (flipAt w a) = a := by
  unfold flipAt;split <;> simp

def wing (x : A × A × A) (w : Fin 3) : A :=
  if w = 0 then x.2.1 else if w = 1 then x.1 else x.2.2

def readAt (x : Panel d R k) (l : Local R k) : Glyph d :=
  layers (wing x l.1) (flipAt l.1 l.2.1) l.2.2.1 l.2.2.2

def cellOf (x : Local R k → Glyph d) (w : Fin 3) : Cell d R k :=
  gather fun t r b => x (w,flipAt w t,r,b)
def join (x : Local R k → Glyph d) : Panel d R k := (cellOf x 1,cellOf x 0,cellOf x 2)

theorem wing_join (x : Local R k → Glyph d) (w : Fin 3) :
    wing (join x) w = cellOf x w := by fin_cases w <;> rfl

theorem cellOf_readAt (x : Panel d R k) (w : Fin 3) :
    cellOf (readAt x) w = wing x w := by simp [cellOf,readAt]

def flatten (d R k : ℕ) : Panel d R k ≃ (Local R k → Glyph d) where
  toFun := readAt
  invFun := join
  left_inv x := by unfold join;rw [cellOf_readAt,cellOf_readAt,cellOf_readAt];rfl
  right_inv x := by
    funext l
    rcases l with ⟨w,t,r,b⟩
    simp [readAt,wing_join,cellOf]

def digitMap (d R k m : ℕ) : Padded d R k m ≃ (Slot R k m → Glyph d) where
  toFun x l := readAt (x l.1) l.2
  invFun x g := (flatten d R k).symm fun l => x (g,l)
  left_inv x := funext fun g => (flatten d R k).symm_apply_apply (x g)
  right_inv x := funext fun l => congrFun ((flatten d R k).apply_symm_apply
    (fun a => x (l.1,a))) l.2


end JointAreaLaws.Packing
