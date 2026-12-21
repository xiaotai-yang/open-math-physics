import JointAreaLaws.Rates.Run

/-! On a bounded chain, the fixed precisions suffice for every conditional query, every contraction tree and the final partition estimate. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Boundary Numeric Kernel Loop
namespace Plan
variable {m : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype J] [DecidableEq J] {a : Plan}
    {E : Finset (Fin m) → Energy (Fin m → a.Physical A)}
    {B : Fin m → Op (a.Register A × a.Register A)}
    {P : Fin m → a.Package A J} {z : ℂ}

def inputs (a : Plan) (B : Fin m → Op (a.Register A × a.Register A))
    (P : Fin m → a.Package A J) (j : J) (s : Finset (Fin m)) :=
  scores a.levels B P j s a.weight_pos a.weight_le

def Measured (a : Plan) (B : Fin m → Op (a.Register A × a.Register A))
    (P : Fin m → a.Package A J) (j : J) (s : Finset (Fin m)) (Q : Block (Double J)) :=
  Numeric.Tree (4*a.size) (4*a.size) (List.ofFn (a.inputs B P j s)) Q

theorem Certificate.leaf (h : a.Certificate (finRotate m) B P E z)
    (ha : Alphabet A a) (j : J) (s : Finset (Fin m)) (i : Fin m)
    (D : Matrix (Double J) (Double J) Digit)
    (he : ∀ l t,‖((Fixed D (3*a.size)).value -
       square a.weight s i (tables a.levels (finRotate m) B P j i)) l t‖ ≤ 4/2^(3*a.size)) :
    Leaf (4*a.size) (4*a.size) (a.inputs B P j s i) (Fixed D (3*a.size)) :=
  (score_leaf h.safe j s a.weight_pos a.weight_le i (h.B_norm i) (h.small i)
    a.localStep_small ha.local_score a.inv_square D he).leaf a.size_pos

omit [Nonempty A] [DecidableEq J] in
theorem Certificate.growth (h : a.Certificate (finRotate m) B P E z) :
    Numeric.Tree.growth (Double J) a.squared (4*a.size) m ≤ a.margin := by
  apply h.labels.score.growth
  · simpa using h.groups
  rw [abs_of_nonneg (show 0 ≤ a.squared by rw [squared_eq];exact sq_nonneg _)]
  exact a.squared_le.trans (exp_le_exp.mpr (by linarith [a.log_min]))

theorem Certificate.read (h : a.Certificate (finRotate m) B P E z) (hm : 0 < m)
    (ht : z.re = 1/2) {j : J} {s : Finset (Fin m)} {Q : Block (Double J)}
    (hq : a.Measured B P j s Q) :
    |(Q.log a.size:ℝ) - log (Process.total a.weight E (upper s))| ≤ a.error := by
  obtain ⟨G,hc,hv⟩ := h.circuit
  have hg : (m:ℝ) ≤ exp a.prec := by simpa using h.groups
  have he := a.pressure_budget h.groups
  rw [Fintype.card_fin] at he hc
  have hh := h.residue
  rw [Fintype.card_fin] at hh
  exact Numeric.answer hm hc hh hv a.target_pos.le a.bound_one h.safe
    ((a.slice_sum z).trans ht) a.weight_pos a.weight_le h.price j s he hq
    (by have := a.size_pos;omega) h.growth a.margin_small
    a.discrepancy_specs.1 a.discrepancy_specs.2 (a.margin_log (h.labels.score.log hg))

theorem Certificate.relative (h : a.Certificate (finRotate m) B P E z) (hm : 0 < m)
    (ht : z.re = 1/2) {j : J} {s : Finset (Fin m)} {Q : Block (Double J)}
    (hq : a.Measured B P j s Q) :
    |(trace Q.value).re - Process.total a.weight E (upper s)| ≤
      a.error*Process.total a.weight E (upper s) := by
  obtain ⟨G,hc,hv⟩ := h.circuit
  have he := a.pressure_budget h.groups
  rw [Fintype.card_fin] at he hc
  have hh := h.residue
  rw [Fintype.card_fin] at hh
  have ht' := Numeric.score_bound hm hc hh hv a.target_pos.le a.bound_one h.safe
    ((a.slice_sum z).trans ht) a.weight_pos a.weight_le h.price j s he hq
    (by have := a.size_pos;omega) h.growth a.margin_small
  exact ht'.trans (mul_le_mul_of_nonneg_right (a.discrepancy_le.trans (exp_le_exp.mpr
    (by linarith [a.prec_min]))) (Process.total_pos a.weight_pos E (R := upper s) ⟨s,by simp [upper]⟩).le)

end Plan


end JointAreaLaws.Rates
