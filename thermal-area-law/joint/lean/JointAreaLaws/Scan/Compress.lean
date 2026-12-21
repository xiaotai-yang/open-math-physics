import JointAreaLaws.Scan.Double
import JointAreaLaws.Kernel.Repeated

/-! End-to-end estimate for dyadic compression of one core. The determinant hypothesis is verified from a single elementary network. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {d n m : ℕ} [NeZero d] {T : ℕ → Level d} {M : Small d (Space X Y W)}
    {l r : Fin d → ℝ} {δ ε t u v : ℝ}

def unpack {Z : Type} [Fintype Z] (P : Small d Z) (T : ℕ → Level d) (n : ℕ) :=
  push (left T n) (right T n) (values P T n)

structure Budget (Z : Type) [Fintype Z] (k n d m : ℕ) (s δ ε : ℝ) : Prop where
  nonnegative : 0 ≤ s
  threshold : 0 < δ
  rank : 0 < m
  cap : Fintype.card Z^2*(m-1) ≤ d
  drop : (Fintype.card Z:ℝ)^2*(4*d*δ) ≤ ε
  small : 4^n*ε ≤ 1
  minors : exp (ticks n*s) / √(m:ℝ)^k ≤ δ/2

theorem compression (h : Valid (Kernel.scale M l r) T δ n)
    (hc : Cost M t) (hm : ∀ a b,‖M a b‖ ≤ exp t)
    (hl : Bounded l u) (hr : Bounded r v)
    (hb : Budget (Space X Y W) k n d m (u+v+t) δ ε) :
    let P := Kernel.scale M l r
    opNorm (left T n) ≤ 1 ∧ opNorm (right T n) ≤ 1 ∧
    size (unpack P T n - multiply P n) ≤ 4^n*ε*exp (ticks n*(u+v+t)) ∧
    size (values P T n) ≤ Fintype.card (Space X Y W)*exp (ticks n*(u+v+t)) := by
  have hu := iterate h hb.threshold hb.rank hb.cap hb.drop hb.small hb.nonnegative
    (scaled_size hm hl hr) (hc.all_levels hl hr hb.rank n hb.nonnegative hb.minors)
  exact ⟨hu.left,hu.right,hu.large,by rw [decode hu];exact hu.local_size⟩


end JointAreaLaws.Scan
