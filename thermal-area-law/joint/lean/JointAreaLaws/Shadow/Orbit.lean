import JointAreaLaws.Shadow.Trial

/-! The exact sequence follows the choices of the finite-precision program. The available precision decreases at a fixed polynomial rate per iteration. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I A : Type} [Format A] {G : Gauge I} {X Y : I → Type}
    [∀ i,Fintype (X i)] {S : Shape G X}
namespace Iteration
variable {T : Iteration S A Y}

structure Orbit (T : Iteration S A Y) where
  a : ℕ
  b : ℕ
  x : ∀ i,Slot (Y := Y) (X := X) i
  y : ∀ t : Trial T, Slot (Y := Y) (X := X) t.i
  beginOk : ∀ i,T.Good i 0 (G.p i-G.limit a i) (x i)
  beginRead : Soft G fun i => T.payload i (x i)
  stepOk : ∀ t,T.Good t.i (t.k+1) (t.s-G.limit b t.i) (y t)
  stepRead : Soft (Trial.gauge T) (fun t => T.payload t.i (y t))

theorem Action.orbit (h : T.Action) {x : ∀ i,Y i}
    (h₀ : ∀ i,T.ok i 0 (x i)) (ht : Soft G (fun i => T.tag i (x i)))
    (hv : Values S (fun i => T.val i (x i))) : Nonempty (Orbit T) := by
  obtain ⟨a,v,ha,hu⟩ := hv.pack G.precision G.digits (fun _ => le_rfl)
  obtain ⟨b,y,hb,hw⟩ := h.step
  exact ⟨⟨a,b,fun i => (x i,v i),y,fun i => ⟨h₀ i,ha i⟩,ht.pair hu,hb,hw⟩⟩

namespace Orbit
variable (R : Orbit T)

def remaining (i : I) (k : ℕ) := G.p i-G.limit R.a i-k*G.limit R.b i
theorem remaining_le (i : I) (k : ℕ) : R.remaining i k ≤ G.p i :=
  (Nat.sub_le _ _).trans (Nat.sub_le _ _)
theorem remaining_next (i : I) (k : ℕ) :
    R.remaining i (k+1) = R.remaining i k-G.limit R.b i := by
  unfold remaining;rw [Nat.succ_mul,Nat.sub_sub (G.p i - _)]

def states (i : I) : ∀ k : ℕ,k ≤ T.n i →
    {x : Slot (Y := Y) (X := X) i // T.Good i k (R.remaining i k) x}
  | 0, _ => ⟨R.x i,by simpa [remaining] using R.beginOk i⟩
  | k+1,hk =>
    let z := states i k (Nat.le_of_succ_le hk)
    let t : Trial T := ⟨i,k,R.remaining i k,z.val,hk,R.remaining_le i k,z.property⟩
    ⟨R.y t,by rw [R.remaining_next];exact R.stepOk t⟩

def cell (i : I) (k : ℕ) := if h : k ≤ T.n i then (R.states i k h).val else R.x i
def data (i : I) (k : ℕ) := T.payload i (R.cell i k)

theorem good (i : I) (k : ℕ) (hk : k ≤ T.n i) :
    T.Good i k (R.remaining i k) (R.cell i k) := by
  unfold cell;rw [dif_pos hk]
  exact (R.states i k hk).property

def next (i : I) (k : ℕ) (hk : k < T.n i) : Trial T :=
  ⟨i,k,R.remaining i k,R.cell i k,hk,R.remaining_le i k,R.good i k hk.le⟩

theorem cell_step (i : I) (k : ℕ) (hk : k < T.n i) :
    R.cell i (k+1) = R.y (R.next i k hk) := by
  rw [cell,dif_pos (show k+1 ≤ T.n i from hk),states]
  unfold next
  dsimp only
  congr 2
  simp only [cell,dif_pos hk.le]

theorem data_step (i : I) (k : ℕ) (hk : k < T.n i) :
    R.data i (k+1) = T.payload i (R.y (R.next i k hk)) := by
  rw [data,R.cell_step i k hk]

theorem sized : Sized G.C.r T.n R.data :=
  T.size (f := owner) turn (fun j => R.remaining (owner j) (turn j))
    (fun j => R.cell (owner j) (turn j)) (fun j => j.property)
    (fun j => R.good _ _ j.property)

def loss (i : I) := G.limit R.a i + T.n i * G.limit R.b i

theorem small : Small G.w R.loss := (G.small _).add (T.length.mul (G.small _))

theorem total (i : I) : G.p i ≤ R.remaining i (T.n i) + R.loss i := by
  unfold remaining loss;omega

theorem enough (k l : ℕ) :
    ∃ t : ℕ,∀ i,G.high t i → G.high k i ∧ ∀ m ≤ T.n i,G.limit l i ≤ R.remaining i m := by
  obtain ⟨t,ht⟩ := (R.small.add (G.small l)).add (G.small k)
  refine ⟨t,?_⟩
  intro i hi
  have hu : R.loss i + G.limit l i + G.limit k i ≤ G.p i := (ht i).trans hi
  refine ⟨by unfold Gauge.high;omega,?_⟩
  intro m hm
  have he := Nat.mul_le_mul_right (G.limit R.b i) hm
  unfold loss at hu;unfold remaining;omega

end Orbit
end Iteration


end JointAreaLaws.Shadow
