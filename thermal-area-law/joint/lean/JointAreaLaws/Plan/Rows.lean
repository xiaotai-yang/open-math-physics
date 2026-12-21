import JointAreaLaws.Plan.Walk

/-! The storage block is rectangular. Each successive tree row leaves room for twice as many address registers. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {m n l s : ℕ}
abbrev Copies (m : ℕ) := Key m
abbrev Place (m n : ℕ) := Cell (Copies m) m n
abbrev Port (m l : ℕ) := Output (Copies m) m l
abbrev Trace (m : ℕ) := Passage (Copies m) m

def N (m : ℕ) := 2^m
theorem N_pos (m : ℕ) : 0 < N m := by unfold N;positivity

def rank {I : Type} [Fintype I] (x : I) := ((Fintype.equivFin I) x).val
theorem rank_lt {I : Type} [Fintype I] (x : I) : rank x < Fintype.card I :=
  ((Fintype.equivFin I) x).isLt
theorem rank_inj {I : Type} [Fintype I] : Function.Injective (rank (I := I)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

theorem key_lt (x : Key m) : rank x < N m := (rank_lt _).trans_eq (key_card _)

theorem combine_lt {i j a b : ℕ} (h : i < a) (k : j < b) : i*b+j < a*b := by
  have ht := Nat.mul_le_mul_right b h
  rw [Nat.succ_mul] at ht;omega

theorem combine_unique {i j a b L : ℕ} (h : j < L) (k : b < L) (he : i*L+j = a*L+b) :
    i = a ∧ j = b := by
  rcases lt_trichotomy i a with hi|rfl|hi
  · have := combine_lt hi h;omega
  · exact ⟨rfl,Nat.add_left_cancel he⟩
  have := combine_lt hi k;omega

def scaleX (m : ℕ) := 10*(m+1)*(width siteDim+1)
def layer (m j : ℕ) := N m * 2^j
def band (m j : ℕ) := scaleX m * layer m j
def row (m s j : ℕ) := s+1 + scaleX m * N m * (2^j-1)

theorem scale_le (m : ℕ) : 2*(m+1) ≤ scaleX m :=
  le_trans (by omega : 2*(m+1) ≤ 10*(m+1)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
theorem layer_pos (m j : ℕ) : 0 < layer m j := Nat.mul_pos (N_pos _) (by positivity)
theorem band_pos (m j : ℕ) : 0 < band m j :=
  Nat.mul_pos ((by omega : 0 < 2*(m+1)).trans_le (scale_le m)) (layer_pos _ _)

@[simp] theorem row_zero (m s : ℕ) : row m s 0 = s+1 := by simp [row]
theorem row_gt (m s j : ℕ) : s < row m s j := by unfold row; omega

theorem row_succ (m s j : ℕ) : row m s (j+1) = row m s j + band m j := by
  have he : 2^(j+1)-1 = (2^j-1)+2^j := by
    rw [pow_succ]
    have : 0 < 2^j := by positivity
    omega
  unfold row band layer;rw [he];ring

theorem row_strict (m s : ℕ) : StrictMono (row m s) := strictMono_nat_of_lt_succ
  (fun j => by rw [row_succ];exact Nat.lt_add_of_pos_right (band_pos _ _))

def col (r : Copies m) (i : Pos m) := rank r * (m+1) + i.val
def treeCol (r : Copies m) (u : Node m) (i : Pos m) :=
  (rank r*2^(depth u)+rank u.2)*(m+1)+i.val

theorem col_range (r : Copies m) (i : Pos m) : col r i < N m * (m+1) :=
  combine_lt (key_lt r) i.isLt

theorem col_inj {r w : Copies m} {i j} (h : col r i = col w j) : r = w ∧ i = j :=
  let ⟨a,b⟩ := combine_unique i.isLt j.isLt h;⟨rank_inj a,Fin.ext b⟩

theorem tree_range (r : Copies m) (u : Node m) (i : Pos m) :
    treeCol r u i < layer m (depth u) * (m+1) :=
  combine_lt (combine_lt (key_lt r) (key_lt u.2)) i.isLt

theorem tree_inj {r w : Copies m} {u v : Node m} {i j}
    (hd : depth u = depth v) (hx : treeCol r u i = treeCol w v j) :
    r = w ∧ u = v ∧ i = j := by
  rcases u with ⟨d,u⟩;rcases v with ⟨a,v⟩
  have he : d = a := Fin.ext hd
  subst a
  obtain ⟨h₁,h₂⟩ := combine_unique i.isLt j.isLt hx
  obtain ⟨h₃,h₄⟩ := combine_unique (key_lt u) (key_lt v) h₁
  have hu := rank_inj h₄
  subst v;exact ⟨rank_inj h₃,rfl,Fin.ext h₂⟩

@[simp] theorem tree_root (r : Copies m) (i : Pos m) : treeCol r (Tree.root m) i = col r i := by
  have he := key_lt (Tree.root m).2
  change rank (Tree.root m).2 < 1 at he
  simp [treeCol,col,show rank (Tree.root m).2 = 0 by omega]

def pos (s : ℕ) (c : Place m n) : Point :=
  match c.1.2 with
  | .inl i => (col c.1.1 c.2,s-(n+1)+i.val)
  | .inr none => (col c.1.1 c.2,s)
  | .inr (some u) => (treeCol c.1.1 u c.2,row m s (depth u))

def tip (s : ℕ) (a : Port m l) : Point :=
  (treeCol a.1.1 (leaf a.1.2) 0,row m s m + 1 + a.2.val)

def corner (s : ℕ) (p : Point) := p.1 ≤ s ∧ p.2 ≤ s

theorem pos_tree (s : ℕ) (r : Copies m) (u : Node m) (j) :
    pos (n := n) s ((r,external u),j) = (treeCol r u j,row m s (depth u)) := rfl

theorem pos_limit (hn : n+1 ≤ s) (v : Place m n) : (pos s v).2 ≤ row m s m := by
  rcases v with ⟨⟨r,i|(_|u)⟩,j⟩
  · change s-(n+1)+i.val ≤ _
    have := row_gt m s m;omega
  · exact (row_gt _ _ _).le
  exact (row_strict _ _).monotone (show depth u ≤ m from Nat.le_of_lt_succ u.1.isLt)


end JointAreaLaws.Plan
