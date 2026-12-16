import Gibbs.Sheet.Plane
import Gibbs.Peierls.Probability

/-! # Arbitrary flips on the plane extend to permutations of all spins -/
noncomputable section
namespace Gibbs.Sheet
open Finset Peierls
variable {d n : ℕ}

def addr (d : ℕ) (v : Vertex n) : innerCube d n := ⟨face d v,face_mem d v⟩

lemma addr_injective (hd : 3 ≤ d) : Function.Injective (addr (n := n) d) :=
  fun _ _ h => face_injective hd (congrArg Subtype.val h)

def readout (d n : ℕ) (s : Bits (innerCube d n)) : Spins n :=
  fun v => s (addr d v)

def flips {α : Type} (v : α → Bool) : (α → Bool) ≃ (α → Bool) where
  toFun s i := s i ^^ v i
  invFun s i := s i ^^ v i
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem flip_symmetry (hd : 3 ≤ d) (n : ℕ) : FlipSymmetry (readout d n) := by
  intro τ
  let v := Function.extend (addr d) τ (fun _ => false)
  refine ⟨flips v,?_⟩
  intro s
  funext i
  change (s (addr d i) ^^ v (addr d i)) = (s (addr d i) ^^ τ i)
  rw [show v (addr d i) = τ i by exact (addr_injective hd).extend_apply τ _ i]

lemma far (hd : 3 ≤ d) {r : ℕ} (u : r < n) :
    Apart r {face d ((0:Index n),0)} {face d (Fin.last n,0)} := by
  intro a ha b hb z
  rw [mem_singleton.mp ha,mem_singleton.mp hb] at z
  have k := z ⟨0,by omega⟩
  simp [face,location] at k
  omega

end Gibbs.Sheet
