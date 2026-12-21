import JointAreaLaws.Machine
import JointAreaLaws.Model
import Mathlib.Data.Nat.Bits

/-!
A sequential bit model. A finite-control machine has a fixed finite number
of binary stacks. At one step it sees only their top symbols and may push
or pop one bit on each stack. The precision and the chain length are inputs.
There is no oracle for matrix entries, spectral data, or transcendental functions.
-/
noncomputable section
namespace JointAreaLaws
namespace Bits


/-- Each binary digit is tagged, so successive integers are self-delimiting. -/
def nat (n : ℕ) : Word := (n.bits.flatMap fun b => [true,b]) ++ [false]
def int (z : ℤ) : Word := decide (z < 0) :: nat z.natAbs
def rat (q : ℚ) := int q.num ++ nat q.den
abbrev Gaussian := ℚ × ℚ
def gaussian (z : Gaussian) := rat z.1 ++ rat z.2
def value (z : Gaussian) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

def fixed (p : ℕ) (x : ℝ) := int ⌊x * 2^p⌋
def fixedC (p : ℕ) (z : ℂ) := fixed p z.re ++ fixed p z.im

def block (n : ℕ) (f : Fin n → Word) : Word := (List.ofFn f).flatten

end Bits

open Gibbs Matrix Real Bits
namespace Box
variable {d : ℕ} (Λ : Box 1 d)

/-- The chain order uses the unique coordinate of the one-dimensional box. -/
def site (i : Fin Λ.length) : Λ.Point := fun j => by
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  exact i

def configAt (Z : Λ.Region) (j : ℕ) : Λ.Config := fun x =>
  if x ∈ Z then
    let k := (Z.filter fun y => (y 0).val < (x 0).val).card
    ⟨(j / d^k % d) % (Λ.spin x + 1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  else 0

/-- A fixed local table is padded to d^|Z|. The outside indices are zero.
The site list fixes the base-d order even for disconnected supports. -/
def localBits (p : ℕ) (Z : Λ.Region) (X : Op Λ.Config) : Word :=
  nat Z.card ++ ((Z.image fun i => (i 0).val).sort (· ≤ ·)).flatMap nat ++
  block (d^Z.card) fun i => block (d^Z.card) fun j =>
    fixedC p (X (Λ.configAt Z i.val) (Λ.configAt Z j.val))

def shapeBits : Word := nat Λ.length ++
  block Λ.length fun i => nat (Λ.spin (Λ.site i) + 1)

end Box

open scoped Matrix.Norms.L2Operator
namespace Box.Local
variable {d R : ℕ} {b : ℝ} {Λ : Box 1 d} (H : Λ.Local R b)

/-- Local tables encode h_Z/J. We exclude the unbounded additive constant
on empty support specifically for the bit model (log Z changes under it).
A list may order the nonzero terms arbitrarily. -/
def Input (p q : ℕ) (w : Word) : Prop :=
  H.term ∅ = 0 ∧ ∃ zs : List Λ.Region, zs.Nodup ∧
    (∀ Z, Z ∈ zs ↔ H.term Z ≠ 0) ∧
    w = Λ.shapeBits ++ nat p ++ nat q ++ fixed p b ++ nat zs.length ++
      zs.flatMap (fun Z => Λ.localBits p Z ((b : ℂ)⁻¹ • H.term Z))

def ProbeInput (k p : ℕ) (V : Op Λ.Config) (w : Word) : Prop :=
  ‖V‖ ≤ 1 ∧ ∃ Z : Λ.Region, Z.card ≤ k ∧ Λ.Supported Z V ∧ w = Λ.localBits p Z V

/-- Precision in bits for the dimensionless local matrices, b and J t.
The constant a is chosen once for the full family. -/
def precision (a n : ℕ) (b τ ε : ℝ) : ℕ :=
  a + ⌈log (n * (2+b+|τ|) / ε) / log 2⌉₊
def accuracy (ε : ℝ) : ℕ := ⌈log (1/ε) / log 2⌉₊

end Box.Local

/-- A train on the doubled chain. Open ends select entry (0,0).
Local dimensions may vary. Padding the virtual spaces to one bond cap
does not change the represented amplitudes. -/
structure Train {d : ℕ} (Λ : Box 1 d) where
  width : ℕ
  tensor : (i : Fin Λ.length) → Fin (Λ.spin (Λ.site i) + 1) →
    Fin (Λ.spin (Λ.site i) + 1) → Fin (width+1) → Fin (width+1) → Gaussian

namespace Train
variable {d : ℕ} {Λ : Box 1 d} (T : Train Λ)

def bond := T.width + 1

def bits : Word :=
  nat T.bond ++ block Λ.length fun i =>
    block (Λ.spin (Λ.site i)+1) fun u => block (Λ.spin (Λ.site i)+1) fun v =>
    block T.bond fun a => block T.bond fun b => gaussian (T.tensor i u v a b)

def slice (x y : Λ.Config) (i : Fin Λ.length) : Op (Fin T.bond) :=
  Matrix.of fun a b => value (T.tensor i (x (Λ.site i)) (y (Λ.site i)) a b)

def amplitude : Op Λ.Config :=
  Matrix.of fun x y => ((List.ofFn (T.slice x y)).prod) ⟨0,Nat.succ_pos _⟩ ⟨0,Nat.succ_pos _⟩

/-- An exact normalization scalar can be specified by the train itself. -/
def normalized : Op Λ.Config := (CkgGap.matHsNorm T.amplitude : ℂ)⁻¹ • T.amplitude
def density := T.normalized * T.normalizedᴴ

end Train
end JointAreaLaws
