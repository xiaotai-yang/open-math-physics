import JointAreaLaws.Divide.Visit

/-! A cost bound for the complete traversal, including the copies on suspended frames. The leaf source is the raw concatenation in physical order. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I : Type} {X : I → Type} {N : I → ℕ}

def raw {X : Type} (f : X → Word) (k : ℕ) (x : Path X k) :=
  (List.ofFn (flat X k x)).flatMap f

theorem raw_one {X : Type} (f : X → Word) (x : X) : raw f 0 x = f x := by
  change (List.ofFn (fun _ : Fin 1 => x)).flatMap f = _
  simp

theorem raw_two {X : Type} (f : X → Word) (k : ℕ) (x : Path X (k+1)) :
    raw f (k+1) x = raw f k x.1 ++ raw f k x.2 := by
  change (List.ofFn (Fin.append (flat X k x.1) (flat X k x.2))).flatMap f = _
  rw [List.ofFn_add,List.flatMap_append]
  simp only [Fin.append_left',Fin.append_right];rfl

structure Pair (N : I → ℕ) (X : I → Type) where
  i : I
  k : ℕ
  lt : k < N i
  left : Path (X i) k
  right : Path (X i) k

def head (z : I → Word) (i : I) (k : ℕ) :=
  decide (k ≠ 0) :: (bits k ++ z i)

abbrev Out (N : I → ℕ) (X : I → Type) :=
  ∀ i,∀ k,k ≤ N i → Path (X i) k → Word

def stepInput (Y : Out N X) (j : Pair N X) :=
  Y j.i j.k j.lt.le j.left ++ Y j.i j.k j.lt.le j.right
def stepOutput (Y : Out N X) (j : Pair N X) :=
  Y j.i (j.k+1) j.lt (j.left,j.right)
def leaves (z : I → Word) (f : ∀ i,X i → Word) (j : Sigma X) :=
  head z j.1 0 ++ f j.1 j.2
def leafy (Y : Out N X) (j : Sigma X) := Y j.1 0 (Nat.zero_le _) j.2

structure System (P : Program) (z : I → Word) (f : ∀ i,X i → Word) (Y : Out N X) (b : I → ℕ) : Prop where
  leaf : ∀ j : Sigma X, Prefix P.leaf (leaves z f j) (leafy Y j) (b j.1)
  fork : ∀ (i : I) (k : ℕ),k < N i → Prefix P.fork (head z i (k+1))
    (head z i k ++ head z i k) (b i)
  header : ∀ (i : I) (k : ℕ),k ≤ N i → Grab P.header false true (head z i k) (b i)
  headerLen : ∀ i k,k ≤ N i → (head z i k).length ≤ b i
  keep : ∀ i k,∀ h : k ≤ N i,∀ x,Grab P.save true false (Y i k h x) (ticks k*b i)
  length : ∀ i k,∀ h : k ≤ N i,∀ x,(Y i k h x).length ≤ ticks k*b i
  merge : ∀ j : Pair N X,Prefix P.merge (stepInput Y j) (stepOutput Y j) (ticks (j.k+1)*b j.i)

variable {P : Program} {z : I → Word} {f : ∀ i,X i → Word} {Y : Out N X} {b r : I → ℕ}

def time (b k : ℕ) := ticks k * ((k+1)*(10*b+50))

theorem System.visit (h : System P z f Y b) (i : I) (k : ℕ) (hk : k ≤ N i)
    (x : Path (X i) k) : P.Visit (head z i k ++ raw (f i) k x) (Y i k hk x) (time (b i) k) := by
  induction k with
  | zero =>
    rw [raw_one]
    have hp : Prefix P.leaf (false::((bits (0:ℕ) ++ z i) ++ f i x)) (Y i 0 hk x) (b i) :=
      h.leaf ⟨i,x⟩
    exact (Program.visit_one hp).mono (by rw [time,ticks];omega)
  | succ k ih =>
    have ha : k < N i := hk
    have he : head z i (k+1) = true :: (bits (k+1) ++ z i) := by simp [head]
    have hf := h.fork i k ha
    rw [he] at hf
    have hu := Program.visit_both hf (h.header i k ha.le) (h.keep i k ha.le x.1)
      (h.merge ⟨i,k,ha,x.1,x.2⟩) (ih ha.le x.1) (ih ha.le x.2)
    rw [raw_two,he]
    refine hu.mono ?_
    have hv := h.length i k ha.le x.1
    have hl := h.headerLen i k ha.le
    have ht := ticks_pos k
    change time (b i) k + time (b i) k +
      (b i+b i+ticks k*b i+ticks (k+1)*b i+3*(head z i k).length+
        3*(Y i k ha.le x.1).length+37) ≤ _
    rw [time,time,ticks]
    nlinarith [Nat.le_mul_of_pos_left (b i) ht]

theorem System.pass (h : System P z f Y b) (hb : Small r b) (hn : Small r N)
    (x : ∀ i,Path (X i) (N i)) :
    Pass r (fun i => ticks (N i)) (fun i => head z i (N i) ++ raw (f i) (N i) (x i))
      (fun i => Y i (N i) le_rfl (x i)) :=
  ⟨P.main,_,(Linear.mul ((hn.add_right 1).mul ((hb.scale 10).add_right 50))).add_right 12,
    fun i => (h.visit i _ le_rfl _).prefix⟩


end JointAreaLaws.Divide
