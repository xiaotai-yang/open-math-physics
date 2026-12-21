import JointAreaLaws.Rates.Words

/-! Combining the two transfer certificates to evaluate a four-layer trace. The central energy and the reference partition function are common to both layers. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Port Channel Loop
namespace Plan
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Nonempty A]
    {a : Plan} {p : Perm I} {z : ℂ} {E : Finset I → Energy (I → a.Physical A)}
    {B : I → Op (a.Register A × a.Register A)} {P : I → a.Package A J}
variable {K : Type} [Fintype K] [DecidableEq K] {y : ℂ} {j : J} {k : K}
    {D : I → Op (a.Register A × a.Register A)} {Q : I → a.Package A K}
    {V W R S : I → Op (a.Physical A)}

def four (a : Plan) (p : Perm I) (B : I → Op (a.Register A × a.Register A))
    (P : I → a.Package A J) (j : J) (D : I → Op (a.Register A × a.Register A))
    (Q : I → a.Package A K) (k : K) (V W R S : I → Op (a.Physical A)) :=
  (((a.transfer p B P j).side V W).pair ((a.transfer p D Q k).side R S))

def composed (p : Perm I) (E : Energy (I → a.Physical A)) (z y : ℂ)
    (V W R S : I → Op (a.Physical A)) :=
  Rates.target E z y (relocate p V) (relocate p W) (relocate p R) (relocate p S)

omit [Nonempty A] in
theorem chain_side (p : Perm I) (j : J) :
    renameOp (order p (a.Register A) (a.Register A) (a.Register A))
      (((a.transfer p B P j).side V W).value p) =
    front (Data.chainOp a.levels p B P) (relocate p V) (relocate p W) := by
  rw [Operator.side_value,front,relocate,relocate,Port.chain p B P j]
  rw [map_mul,map_mul,map_mul,← star_eq_conjTranspose,map_star,star_eq_conjTranspose]
  rfl

omit [Nonempty A] in
theorem chain_four :
    trace ((a.four p B P j D Q k V W R S).value p) =
    trace (front (Data.chainOp a.levels p B P) (relocate p V) (relocate p W) *
      front (Data.chainOp a.levels p D Q) (relocate p R) (relocate p S)) := by
  rw [four,Operator.pair_value,← Loop.trace_rename (order p (a.Register A)
    (a.Register A) (a.Register A)),map_mul,chain_side,chain_side]

def sideSize (E : Energy (I → a.Physical A)) := exp (2+1*(1/4:ℝ))*Process.volume E (1/4)

theorem side_power (E : Energy (I → a.Physical A)) :
    sideSize (a := a) E ^2 * sideSize E ^2 = exp 9 * E.Z := by
  have hv : Process.volume E (1/4)^4 = E.Z := by
    rw [Process.volume,← Real.exp_nat_mul];push_cast
    rw [show 4*(log E.Z*(1/4)) = log E.Z by ring,exp_log E.Z_pos]
  rw [show sideSize E ^ 2 * sideSize E ^ 2 = sideSize E^4 by ring,
    sideSize,mul_pow,hv,← Real.exp_nat_mul];norm_num

theorem Certificate.analytic (h : a.Certificate p B P E z) (g : a.Certificate p D Q E y)
    (hz : z.re = 1/4) (hy : y.re = 1/4)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z)
    (hv : ∀ i,‖V i‖ ≤ 1) (hw : ∀ i,‖W i‖ ≤ 1) (hr : ∀ i,‖R i‖ ≤ 1) (hs : ∀ i,‖S i‖ ≤ 1)
    (j : J) (k : K) :
    ‖trace ((a.four p B P j D Q k V W R S).value p) -
      ((E ∅).Z:ℂ)*composed p (E ∅) z y V W R S‖ ≤ 15*a.error*(E ∅).Z := by
  rw [chain_four]
  exact trace_words (h.raw (by linarith) hu) (g.raw (by linarith) hu)
    hz hy a.error_pos.le a.error_one (relocate_norm p hv) (relocate_norm p hw)
    (relocate_norm p hr) (relocate_norm p hs)

theorem Certificate.budget (h : a.Certificate p B P E z) (g : a.Certificate p D Q E y)
    (hz : z.re = 1/4) (hy : y.re = 1/4)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z)
    (hv : ∀ i,‖V i‖ ≤ 1) (hw : ∀ i,‖W i‖ ≤ 1) (hr : ∀ i,‖R i‖ ≤ 1) (hs : ∀ i,‖S i‖ ≤ 1)
    (j : J) (k : K) :
    (a.four p B P j D Q k V W R S).Limit p 1 (a.fault^4) (exp 9*(E ∅).Z) (a.stepCost^4) := by
  have hl := h.limit j (by linarith) hu
  have ht := g.limit k (by linarith) hu
  rw [hz] at hl;rw [hy] at ht
  rw [← side_power (a := a)]
  exact hl.four ht hv hw hr hs

end Plan


end JointAreaLaws.Rates
