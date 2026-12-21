import JointAreaLaws.Code.Index

/-! Uniform matrix access, row construction, and the maximum over the real and imaginary digits in a matrix. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J : Type} {C : Context I} {D : Context J}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {A : Type} [Format A] {e : ∀ i,Order (X i)} {f : ∀ i,Order (Y i)}
    {M : ∀ i, Matrix (X i) (Y i) A}

theorem max_le_iff (l : List ℕ) (n b : ℕ) :
    l.foldl max n ≤ b ↔ n ≤ b ∧ ∀ k ∈ l,k ≤ b := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih];simp [and_assoc]

theorem balanced_max : Balanced natural max := by
  intro a b;dsimp [natural]
  rw [Nat.max_def];split <;> nlinarith

theorem Width.maximum (h : Width C X) (e : ∀ i,Order (X i))
    (F : ∀ i,X i → ℕ) (hf : Access C e F) :
    Calc C (fun i => Finset.univ.sup (F i)) := by
  apply ((h.array e F hf).reduce natural 0 max balanced_max (fun _ _ _ _ => Calc.max)).congr
  intro i
  have he (b : ℕ) :
      (table (e i) (F i)).foldl max 0 ≤ b ↔ Finset.univ.sup (F i) ≤ b := by
    rw [max_le_iff,Finset.sup_le_iff]
    constructor
    · intro ha x _
      exact ha.2 _ (List.mem_ofFn.mpr ⟨e i x,by simp⟩)
    intro ha;refine ⟨Nat.zero_le _,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact ha _ (Finset.mem_univ _)
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

abbrev MatrixBits (A : Type) := List (List A)

def rows {X Y : Type} [Fintype X] [Fintype Y] (e : Order X) (f : Order Y) (M : Matrix X Y A) :=
  table e (fun i => table f (M i))

def Entries (C : Context I) (e : ∀ i,Order (X i)) (f : ∀ i,Order (Y i))
    (M : ∀ i,Matrix (X i) (Y i) A) :=
  ∀ (J : Type) (D : Context J) (g : J → I) (x : ∀ j,X (g j)) (y : ∀ j,Y (g j)),
    Extension C D g → Calc D (fun j => (e (g j) (x j)).val) →
    Calc D (fun j => (f (g j) (y j)).val) → Calc D (fun j => M (g j) (x j) (y j))

theorem Width.matrix (h : Width C X) (w : Width C Y)
    (e : ∀ i,Order (X i)) (f : ∀ i,Order (Y i)) (M : ∀ i,Matrix (X i) (Y i) A)
    (hm : Entries C e f M) : Calc C fun i => rows (e i) (f i) (M i) := by
  apply h.array e (fun i a => table (f i) (M i a))
  intro J D g x hg hx
  apply (w.pull hg).array (fun j => f (g j)) (fun j => M (g j) (x j))
  intro K E u y hu hy
  exact hm K E (g ∘ u) (fun k => x (u k)) y (hg.trans hu) (hu.lift hx) hy

theorem Calc.entries (h : Calc C (fun i => rows (e i) (f i) (M i))) : Entries C e f M := by
  intro J D g x y hg hx hy
  have hu := Calc.access (F := fun i a => table (f i) (M i a)) (e := e) h J D g x hg hx
  have hv := Calc.atIndex (F := fun j v => M (g j) (x j) ((f (g j)).symm v))
    hu (k := fun j => f (g j) (y j)) hy
  simpa using hv

theorem Width.maxMatrix (h : Width C X) (w : Width C Y) (e : ∀ i,Order (X i))
    (f : ∀ i,Order (Y i)) (M : ∀ i,Matrix (X i) (Y i) ℕ) (hm : Entries C e f M) :
    Calc C (fun i => Finset.univ.sup (fun j : X i × Y i => M i j.1 j.2)) := by
  have hu : Calc C (fun i => Finset.univ.sup (fun j => Finset.univ.sup (M i j))) := by
    apply h.maximum e
    intro J D g x hg hx
    apply (w.pull hg).maximum (fun j => f (g j)) (fun j => M (g j) (x j))
    intro K E u y he hy
    exact hm _ _ (g ∘ u) (fun k => x (u k)) y (hg.trans he) (he.lift hx) hy
  refine hu.congr fun i => ?_
  simpa using (Finset.sup_product_left Finset.univ Finset.univ
    (fun j : X i × Y i => M i j.1 j.2)).symm


end JointAreaLaws.Code
