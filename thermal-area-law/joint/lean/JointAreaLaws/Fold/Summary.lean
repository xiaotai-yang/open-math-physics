import JointAreaLaws.Fold.Order

/-! An interval summary stores the two endpoint labels and the ordered product of all interior transitions. Concatenating summaries adds exactly one transition when both intervals are nonempty. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {X J : Type} {p : ℕ} {W : X → X → Block J}
    {l r : List X} {x y : X}

def links (W : X → X → Block J) (l : List X) := l.zipWith W l.tail

theorem links_nil (W : X → X → Block J) : links W [] = [] := rfl
theorem links_one (W : X → X → Block J) (x : X) : links W [x] = [] := rfl
theorem links_cons (W : X → X → Block J) (x y : X) (l : List X) :
    links W (x::y::l) = W x y :: links W (y::l) := rfl

theorem links_append (W : X → X → Block J) (x y : X) (l r : List X) :
    links W ((l++[x])++y::r) = (links W (l++[x]) ++ [W x y]) ++ links W (y::r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.cons_append,links_cons] at ih ⊢
      rw [ih]

theorem links_length (W : X → X → Block J) (l : List X) :
    (links W l).length = l.length-1 := by simp [links]

theorem links_mem {M : Block J} (h : M ∈ links W l) :
    ∃ x ∈ l,∃ y ∈ l,W x y = M := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
  unfold links
  rw [List.getElem_zipWith]
  exact ⟨_,List.getElem_mem _,_,List.mem_of_mem_tail (List.getElem_mem _),rfl⟩

abbrev Summary (X J : Type) := Option (X × X × Option (Block J))

def single (J : Type) (x : X) : Summary X J := some (x,x,none)

variable [Fintype J]

def join (W : X → X → Block J) (p : ℕ) : Summary X J → Summary X J → Summary X J
  | none,v => v
  | some u,none => some u
  | some (a,b,u),some (c,d,v) => some (a,d,compose p (compose p u (some (W b c))) v)

def finish (W : X → X → Block J) (p : ℕ) : Summary X J → Option (Block J)
  | none => none
  | some (a,b,u) => compose p u (some (W b a))

def correct (W : X → X → Block J) (p : ℕ) (l : List X) : Summary X J → Prop
  | none => l = []
  | some (a,b,u) => l.head? = some a ∧ l.getLast? = some b ∧ Ordered p (links W l) u

variable {u v : Summary X J}

theorem correct.single (W : X → X → Block J) (p : ℕ) (x : X) :
    correct W p [x] (Fold.single J x) := ⟨rfl,rfl,.empty⟩

theorem correct.join (h : correct W p l u) (g : correct W p r v) :
    correct W p (l++r) (Fold.join W p u v) := by
  rcases u with _|⟨a,b,u⟩
  · change l = [] at h;subst l;exact g
  rcases v with _|⟨c,d,v⟩
  · change r = [] at g;subst r;simpa only [List.append_nil] using h
  obtain ⟨ha,hb,hu⟩ := h
  obtain ⟨hc,hd,hv⟩ := g
  refine ⟨by rw [List.head?_append,ha];rfl,by rw [List.getLast?_append,hd];rfl,?_⟩
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp hb
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hc
  rw [links_append]
  exact (hu.join (.leaf _)).join hv

def forward (W : X → X → Block J) (p : ℕ) (l : List X) :=
  l.foldl (fun u x => join W p u (single J x)) none
def backward (W : X → X → Block J) (p : ℕ) (l : List X) :=
  l.foldr (fun x u => join W p (single J x) u) none

theorem forward_snoc (W : X → X → Block J) (p : ℕ) (l : List X) (x : X) :
    forward W p (l++[x]) = join W p (forward W p l) (single J x) := by
  rw [forward,List.foldl_append];rfl

theorem forward_correct (W : X → X → Block J) (p : ℕ) (l : List X) :
    correct W p l (forward W p l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [forward_snoc];exact ih.join (.single _ _ _)

theorem backward_correct (W : X → X → Block J) (p : ℕ) (l : List X) :
    correct W p l (backward W p l) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (correct.single W p x).join ih


end JointAreaLaws.Fold
