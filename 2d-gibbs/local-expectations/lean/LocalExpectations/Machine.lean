import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Randomized programs with bit costs

The running times of the paper count bit operations, and the data can be read at any address. This file defines
such a machine.

* The memory `Mem` holds one bit at every address.
* An instruction `Instr` applies a function of two bits, tosses a fair coin, or moves one bit from or to an
  address that is computed at run time. A move costs one unit for each bit of the computed address, and one more.
* A `Program` is a list of instructions. Its running time `Program.cost` is the sum of the costs, so it is the
  same for all inputs and all outcomes of the coins.
* `Program.law P m` is the law of the memory after running `P` on the memory `m`.

A program may depend on the size of the problem and on the accuracy, but not on the data, which are read from the
memory. So this is a nonuniform model, as for circuits, with random access.

Numbers are stored in binary. `Mem.nat` reads a natural number and `Mem.fixed` a real number in fixed-point
form: the digits hold `2^p x + 2^(l-1)` for a number `x` with `p` fractional bits and `l` digits in total.
-/

noncomputable section
open scoped ENNReal

namespace LocalExpectations

/-- One bit at every address. -/
abbrev Mem := ℕ → Bool

/-- The natural number with the binary digits at the given addresses, the lowest digit first. -/
def Mem.nat (m : Mem) : List ℕ → ℕ
  | [] => 0
  | a :: l => (m a).toNat + 2 * Mem.nat m l

/-- The real number with `p` fractional bits that is stored at the given addresses, with an offset. -/
def Mem.fixed (m : Mem) (p : ℕ) (l : List ℕ) : ℝ := ((m.nat l : ℝ) - 2 ^ (l.length - 1)) / 2 ^ p

/-- One step of a program. -/
inductive Instr
  /-- Write `f x y` to the address `dst`, where `x` and `y` are the bits at `a` and `b`. -/
  | gate (dst a b : ℕ) (f : Bool → Bool → Bool)
  /-- Write a fair coin to the address `dst`. -/
  | coin (dst : ℕ)
  /-- Copy the bit at the address `base + i` to `dst`, where `i` is the number stored at `addr`. -/
  | load (dst base : ℕ) (addr : List ℕ)
  /-- Copy the bit at `src` to the address `base + i`, where `i` is the number stored at `addr`. -/
  | store (src base : ℕ) (addr : List ℕ)

namespace Instr

/-- The number of bit operations of an instruction. -/
def cost : Instr → ℕ
  | gate _ _ _ _ => 1
  | coin _ => 1
  | load _ _ addr => addr.length + 1
  | store _ _ addr => addr.length + 1

/-- The memory after one instruction. Only `coin` uses the bit `c`. -/
def exec (m : Mem) (c : Bool) : Instr → Mem
  | gate dst a b f => Function.update m dst (f (m a) (m b))
  | coin dst => Function.update m dst c
  | load dst base addr => Function.update m dst (m (base + m.nat addr))
  | store src base addr => Function.update m (base + m.nat addr) (m src)

end Instr

/-- A program is a list of instructions. -/
abbrev Program := List Instr

namespace Program

/-- The running time in bit operations. -/
def cost (P : Program) : ℕ := (P.map Instr.cost).sum

/-- The law of the memory after running the program. Every instruction gets an independent fair coin, and only
the instructions `coin` use it. -/
def law : Program → Mem → PMF Mem
  | [], m => PMF.pure m
  | i :: P, m => (PMF.uniformOfFintype Bool).bind fun c => law P (i.exec m c)

end Program

/-- The probability of a set, as a real number. -/
def prob {α : Type*} (p : PMF α) (A : Set α) : ℝ := (p.toOuterMeasure A).toReal

end LocalExpectations
