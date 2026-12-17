import Gibbs.Open3.CheckEnergy
import Gibbs.Open3.Coupling
import Gibbs.Open3.LineField

/-! # Adding the onsite fields to the check interaction -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K J : ℝ}

open Real Open3.Tube
variable {c : Scales d} {w β : ℂ} {s : Bits U.sites}

def potential (S : Slab d) (P : Region d) (c : Scales d) (w β : ℂ) :=
  S.hardware c.e.K + field P 2 (fun _ => -c.coupling w) +
    field (S.side S.edges) 2 (fun _ => β)

def limitCost (c : Scales d) := checkBound d c.e.K + 2 + 3*c.e.K

lemma limitCost_pos (c : Scales d) : 0 < limitCost c := by
  unfold limitCost
  linarith [checkBound_pos d (zero_le_one.trans c.e.Kpos),c.e.Kpos]

lemma form : Diagonal (S.potential P c w β) :=
  (hardware_form.add field_diagonal).add field_diagonal

lemma herm (u : β.im = 0) : HermitianOn Λ (S.potential P c 0 β) :=
  (hardware_herm.add (field_self (fun _ _ => c.coupling_real.neg))).add
    (field_self (fun _ _ => Complex.conj_eq_iff_im.mpr u))

lemma radius : RangeOn Λ (S.potential P c w β) 2 :=
  (hardware_range.add field_range).add field_range

lemma incident (i : ‖w‖ ≤ 1) (j : ‖β‖ ≤ 3*c.e.K) :
    Incident Λ (S.potential P c w β) (limitCost c) :=
  ((hardware_bound (zero_le_one.trans c.e.Kpos)).add
    (field_incident (by norm_num) (fun _ _ => by rw [norm_neg];exact c.coupling_bound i))).add
    (field_incident ((norm_nonneg _).trans j) (fun _ _ => j))

lemma potential_off (k : Apart 50 (S.side S.edges) X) (j : Y ∈ supports X) :
    S.potential P c w 0 Y = S.potential P c w β Y := by
  have h : Disjoint (S.side S.edges) Y :=
    disjoint_left.mpr (fun _ i l => k _ i _ ((mem_supports.mp j).2 l) (near_self _ _))
  simp only [potential,Pi.add_apply,field_off h]

lemma potential_diff (u : P ⊆ S.sites) (i : ‖w‖ ≤ 1) :
    DifferentiableAt ℂ (fun z => total S.sites (S.potential P c z β)) w := by
  simp only [potential,total_add,field_total u]
  apply DifferentiableAt.add_const
  apply DifferentiableAt.const_add
  exact DifferentiableAt.fun_sum fun _ _ => (c.diff i).neg.smul (differentiableAt_const _)

def value (U : Slab d) (E P F : Region d) (c : Scales d) (w β : ℂ)
    (s : Bits U.sites) :=
  (c.e.K:ℂ) * U.violations E s + -c.coupling w * moment P s + β * moment F s

lemma Within.potential_eq (u : Within U S) :
    total U.sites (S.potential P c w β) =
      diagonal (U.value S.edges (P ∩ U.sites) (S.side S.edges ∩ U.sites) c w β) := by
  rw [potential,total_add,total_add,u.energy,const_z,const_z,diagonal_add,diagonal_add]
  rfl

lemma Layout.potential_eq (l : Layout S T n C) :
    total S.sites (S.potential (S.family C) c w β) =
      diagonal (S.value S.edges (S.family C) (S.side S.edges) c w β) := by
  rw [(full S).potential_eq,inter_eq_left.mpr (l.subset.trans (filter_subset _ _)),
    inter_eq_left.mpr (l.boundary.trans (filter_subset _ _))]

lemma path_weight (i : ‖w‖ ≤ 1) (s : Bits U.sites) :
    Complex.exp (-U.value E P F c w β s) =
      c.factor w ^ P.card * ((∏ x ∈ (U.checks E).read s, U.price E c x) *
        product P (fugacity c.α w) (phase s)) * Complex.exp (-β * moment F s) := by
  rw [value,neg_add,neg_add]
  rw [Complex.exp_add,Complex.exp_add,← neg_mul,U.payment,neg_mul,neg_neg,c.path i,← neg_mul β]
  ring

end Slab
end Gibbs.Open3
