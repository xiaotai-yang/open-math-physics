import JointAreaLaws.Boundary.Splice

/-! Opening an arbitrary set of virtual bonds in the transfer matrices and bounding the corresponding physical operator. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel Loop
variable {I X Y Z J : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype J] [DecidableEq J]
    {n d : ℕ} [NeZero d]

def atLabel (u : I → J) (S : Finset I) (i : I) (j : J) := if i ∈ S then u i else j

def openTile (p : Perm I) (S : Finset I) (j : J) (a b : I → J) (T : I → Tile J X) (i : I) :
    Tile J X := fun l r =>
  if i ∈ S → l = j then T i (atLabel b S i l) (atLabel a S (p i) r) else 0

def openFlag (p : Perm I) (S F : Finset I) (j : J) (a b : I → Bool × J) (T : I → FlagTile J X)
    (i : I) : Tile J X := fun l r =>
  let x := atLabel b S i (bits I F i,l)
  let y := atLabel a S (p i) (bits I F (p i),r)
  if i ∈ S → l = j then T i x.1 y.1 x.2 y.2 else 0

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem open_eq (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (n : ℕ) (j : J) (S F : Finset I) (a b : I → Bool × J) :
    patchOp n p B P j F S a b =
      renameOp (order p X Y Z) (evaluate p (openFlag p S F j a b (tables n p B P j))) := by
  rw [patchOp,Data.chainOp,Loop.assemble_eq]
  apply congrArg (renameOp _)
  apply congrArg (evaluate p)
  funext i l r
  by_cases hi : i ∈ S
  · by_cases hl : l = j
    · subst l;by_cases ht : p i ∈ S <;>
        simp [openFlag,site,localTable,tables,patched,chosen,splice,Data.joinGate,hi,ht,atLabel]
    by_cases ht : p i ∈ S <;>
      simp [openFlag,site,patched,chosen,splice,hi,hl,ht] <;> ext <;> simp [matKron]
  by_cases ht : p i ∈ S <;>
    simp [openFlag,site,localTable,tables,patched,chosen,splice,Data.joinGate,hi,ht,atLabel]

def ordinary (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z) (i : I) :=
  localTable n (B i) (P i) (P (p i))

omit [Fintype X] [Nonempty X] [Nonempty Y] [Nonempty Z] [Fintype J] in
theorem open_empty (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (n : ℕ) (j : J) (S : Finset I) (a b : I → J) :
    openFlag p S S j (fun i => (false,a i)) (fun i => (false,b i)) (tables n p B P j) =
      openTile p S j a b (ordinary n p B P) := by
  funext i l r
  by_cases hi : i ∈ S <;> by_cases ht : p i ∈ S <;>
    simp [openFlag,openTile,atLabel,tables,Loop.select,bits,ordinary,hi,ht]

variable {G : I → Energy (X × Y × Z)} {E : Finset I → Energy (I → X × Y × Z)}
  {P : I → Data d J X Y Z} {p : Perm I} {B : I → Op (Z × Y)}
  {z : ℂ} {x η r c : ℝ}

structure Stable (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (E : Finset I → Energy (I → X × Y × Z)) (z : ℂ) (r c : ℝ) : Prop where
  nn : 0 ≤ r
  one : 1 ≤ c
  safe : ∀ i,Safe n (P i) c
  spec : ∃ (x η : ℝ) (G : I → Energy (X × Y × Z)),
    Process.Circuit (buffer X (pairGates p B)) G E z (ticks n) x η ∧ ticks n*η ≤ 1 ∧
    ∀ i,Realized n (P i) (G i) z r

theorem Stable.bound (h : Stable n p B P E z r c) (j : J) {S F : Finset I} (hf : S ⊆ F)
    (a b : I → Bool × J) :
    sx (ticks n*z.re) (evaluate p (openFlag p S F j a b (tables n p B P j))) ≤
      (c^3)^S.card * envelope E (ticks n*z.re) r F := by
  obtain ⟨_,_,_,hc,ht,hv⟩ := h.spec
  have hu := patch_bound hc ht h.nn h.one hv h.safe j hf a b
  rw [open_eq] at hu
  exact (sx_relabel _ _ _).symm.trans_le hu


end JointAreaLaws.Boundary
