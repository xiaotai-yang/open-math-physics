import JointAreaLaws.Port.Cost

/-! An interval with marked changes at either end. Their costs add under concatenation, including changes applied after a subproduct has been formed. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

structure Source (J : Type) where
  row : J → ℂ
  raw : Op J
  unit : ∀ j,‖row j‖ ≤ 1

def Source.matrix (P : Source J) := diagonal P.row * P.raw

structure Cell (J : Type) [Fintype J] [DecidableEq J] where
  fromSite : Source J
  L : Op J
  R : Op J
  k : ℕ
  l : ℕ
  before : Switch (diagonal fromSite.row) L k
  after : Switch 1 R l

def Cell.cost (P : Cell J) := P.k + P.l
def Cell.matrix (P : Cell J) := P.L*P.fromSite.raw*P.R
def usual (L : List (Source J)) := (L.map Source.matrix).prod
def sites (D : List (Cell J)) := D.map Cell.fromSite
def total (D : List (Cell J)) := (D.map Cell.cost).sum
def product (D : List (Cell J)) := (D.map Cell.matrix).prod

def Atom (L : List (Source J)) (M : Op J) (k : ℕ) :=
  ∃ D : List (Cell J),sites D = L ∧ product D = M ∧ total D ≤ k

def Cell.normal (A : Source J) : Cell J :=
  ⟨A,diagonal A.row,1,0,0,Or.inl rfl,Or.inl rfl⟩

def Cell.left (P : Cell J) (a b : J) : Cell J :=
  ⟨P.fromSite,Matrix.single a b 1 * P.L,P.R,P.k+1,P.l,
    P.before.left P.fromSite.unit _ _,P.after⟩
def Cell.right (P : Cell J) (a b : J) : Cell J :=
  ⟨P.fromSite,P.L,P.R*Matrix.single a b 1,P.k,P.l+1,P.before,P.after.right _ _⟩

omit [Nonempty J] in
theorem empty : Atom ([] : List (Source J)) 1 0 := ⟨[],rfl,rfl,le_rfl⟩

omit [Nonempty J] in
theorem singleton (u : Cell J) : Atom [u.fromSite] u.matrix u.cost :=
  ⟨[u],rfl,by simp [product],by simp [total]⟩

variable {L R : List (Source J)} {M N : Op J} {k l : ℕ}

omit [Nonempty J] in
theorem Atom.mul (h : Atom L M k) (g : Atom R N l) :
    Atom (L++R) (M*N) (k+l) := by
  obtain ⟨D,rfl,rfl,hd⟩ := h
  obtain ⟨U,rfl,rfl,hu⟩ := g
  exact ⟨D++U,by simp [sites],by simp [product],by
    simp only [total,List.map_append,List.sum_append];exact add_le_add hd hu⟩

omit [Nonempty J] in
theorem normal (L : List (Source J)) : Atom L (usual L) 0 := by
  induction L with
  | nil => exact empty
  | cons A L ih =>
    have he := (singleton (Cell.normal A)).mul ih
    simpa [usual,Cell.normal,Cell.cost,Cell.matrix] using he

omit [Nonempty J] in
theorem fixed (A : Source J) (a b c d : J) :
    Atom [A] (Matrix.single a b 1 * A.raw * Matrix.single c d 1) 2 :=
  singleton (J := J) ⟨A,_,_,1,1,Or.inr ⟨single_unit a b,le_rfl⟩,
    Or.inr ⟨single_unit c d,le_rfl⟩⟩

theorem Atom.left (h : Atom L M k) (hn : L ≠ []) (a b : J) :
    Atom L (Matrix.single a b 1 * M) (k+1) := by
  obtain ⟨D,rfl,rfl,hd⟩ := h
  cases D with
  | nil => exact (hn rfl).elim
  | cons u D =>
    refine ⟨u.left a b :: D,rfl,?_,?_⟩
    · simp [product,Cell.left,Cell.matrix,Matrix.mul_assoc]
    simp [total,Cell.cost,Cell.left] at hd ⊢;omega

theorem Atom.right (h : Atom L M k) (hn : L ≠ []) (a b : J) :
    Atom L (M * Matrix.single a b 1) (k+1) := by
  obtain ⟨D,rfl,rfl,hd⟩ := h
  cases D using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton D u =>
    refine ⟨D ++ [u.right a b],by simp [sites,Cell.right],?_,?_⟩
    · simp [product,Cell.right,Cell.matrix,Matrix.mul_assoc]
    simp [total,Cell.cost,Cell.right] at hd ⊢;omega

theorem Atom.frame (h : Atom L M k) (hn : L ≠ []) (a b c d : J) :
    Atom L (Matrix.single a b 1 * M * Matrix.single c d 1) (k+2) :=
  (h.left hn a b).right hn c d


end JointAreaLaws.Numeric
