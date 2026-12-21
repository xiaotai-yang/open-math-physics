import JointAreaLaws.Channel.Wings

/-! Local data for a tensor network with one core output, one virtual label, and two boundary histories. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {J K X Y Z : Type} [Fintype J] [Fintype K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {n : ℕ}

structure Packet (n : ℕ) (J X Y Z : Type) where
  core : J → Op X
  first : J → Op (Fin n → Y)
  last : J → Op (Fin n → Z)

def Shows (P : Packet n J X Y Z) (F : Op (Fin n → X × Y × Z)) := ∀ x y,
  output n x y F = ∑ j,P.core j x y • joint (P.first j) (P.last j)

def packetSum (P : K → Packet n J X Y Z) (c : K → ℂ) : Packet n (K × J) X Y Z where
  core p := c p.1 • (P p.1).core p.2
  first p := (P p.1).first p.2
  last p := (P p.1).last p.2

theorem shows_sum {P : K → Packet n J X Y Z} {F : K → Op (Fin n → X × Y × Z)}
    (c : K → ℂ) (h : ∀ i,Shows (P i) (F i)) :
    Shows (packetSum P c) (∑ i,c i • F i) := by
  intro x y
  simp only [packetSum,Fintype.sum_prod_type,map_sum,map_smul,h _ _ _,Finset.smul_sum,
    smul_smul,Matrix.smul_apply,smul_eq_mul]

def absent (n : ℕ) (J X Y Z : Type) [DecidableEq J] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (i : J) : Packet n J X Y Z where
  core j := if i = j then 1 else 0
  first _ := 1
  last _ := 1

theorem shows_absent [DecidableEq J] (i : J) : Shows (absent n J X Y Z i) 1 := by
  intro x y
  rw [output_one,sum_eq_single i]
  · simp [absent,joint,matKron_one]
  · intro j _ h;simp [absent,Ne.symm h]
  simp

variable {d : ℕ}

def compressed (n : ℕ) (l r : Fin d → ℝ) (L : Fin d → Op Y) (R : Fin d → Op Z)
    (M : Scan.Small d X) (T : ℕ → Scan.Level d) : Packet (ticks n) (Fin d × Fin d) X Y Z where
  core j := Scan.values M T n j.1 j.2
  first j := wing n l L (Scan.left T n) j.1
  last j := wing n r R (conjugate (Scan.right T n)) j.2

theorem shows_compressed (n : ℕ) (l r : Fin d → ℝ) (L : Fin d → Op Y) (R : Fin d → Op Z)
    (M : Scan.Small d X) (T : ℕ → Scan.Level d) :
    Shows (compressed n l r L R M T)
      (corrected l r (edges L R) M n (Scan.unpack M T n)) := by
  intro x y
  rw [output_corrected,Scan.unpack,output_push,Fintype.sum_prod_type];rfl


end JointAreaLaws.Channel
