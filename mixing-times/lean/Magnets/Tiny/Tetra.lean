import Magnets.Tiny.Codes

/-! # Spectral certificate for four spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

set_option maxHeartbeats 2000000

theorem d4_parts : times 3 d4 = plus (sub (times 12 (idm Four)) (times 2 p6)) (times 2 q12) :=
  eq_of_check (by decide +kernel)

theorem p6_adj : adj p6 = p6 :=
  eq_of_check (by decide +kernel)

theorem p6_sq : mul p6 p6 = times 6 p6 :=
  eq_of_check (by decide +kernel)

theorem q12_adj : adj q12 = q12 :=
  eq_of_check (by decide +kernel)

theorem q12_sq : mul q12 q12 = times 12 q12 :=
  eq_of_check (by decide +kernel)

theorem perp : mul q12 p6 = zeros Four Four :=
  eq_of_check (by decide +kernel)

theorem r6_adj : adj r6 = r6 :=
  eq_of_check (by decide +kernel)

theorem c2_adj : adj c2 = times (-1) c2 :=
  eq_of_check (by decide +kernel)

theorem cc : mul c2 c2 = times (-2) p6 :=
  eq_of_check (by decide +kernel)

theorem rr : mul r6 r6 = times 6 p6 :=
  eq_of_check (by decide +kernel)

theorem rc : mul r6 c2 = times (-1) (mul c2 r6) :=
  eq_of_check (by decide +kernel)

theorem cp : mul c2 p6 = times 6 c2 :=
  eq_of_check (by decide +kernel)

theorem rp : mul r6 p6 = times 6 r6 :=
  eq_of_check (by decide +kernel)

end Chiral.Tiny
end Magnets
