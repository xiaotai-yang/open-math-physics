import Gibbs.Pulse.Action

/-! # The displacement sees only the failure at its site -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pulse
open Alignment CkgGap Double Loewner Shift
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {d p : ℕ} {Λ I : Region d} {x : Λ}
open Register Rotation Sandwich Purity

lemma embedded (i : I ⊆ Λ) (P : Op (Bits I)) :
    (Layout.data d).incl i (displace P) = displace (localOp i P) := by
  exact image _ _ (RealForm.localOp i) P

lemma one_site (x : Λ) (j : Option Axis) :
    ∃ P : Op (Bits ({x.val} : Region d)), P ∈ unitary _ ∧
      localOp (singleton_subset_iff.mpr x.property) P = site x j := by
  cases j with
  | none => exact ⟨1,one_mem _,map_one _⟩
  | some j =>
    have h : pauli j ∈ unitary _ := by
      rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,(pauli_hermitian j).eq,
        pauli_square]
    exact ⟨_,tensor_unit (renameOp (readBit x.val)) h,rfl⟩

lemma supported {D : Layout d} (w : Vacuum D) (i : I ⊆ Λ) (B : Op (D.V I))
    (h : B * (w.state I).mat = 0) :
    D.incl i B * miss w Λ I = D.incl i B := by
  rw [miss,pass_at w i,Vacuum.successOn,Matrix.mul_sub,Matrix.mul_one,←map_mul,
    h,map_zero,sub_zero]

def hit (x : Λ) (j : Option Axis) : Op ((Layout.data d).V Λ) := displace (site x j)

lemma factor (x : Λ) (j : Option Axis) :
    hit x j * miss (zeroData d) Λ {x.val} = hit x j := by
  let i := singleton_subset_iff.mpr x.property
  obtain ⟨P,k,a⟩ := one_site x j
  have e : displace P * (purification (CKG.flat (Bits ({x.val}:Region d))).gibbs).mat = 0 := fixed k
  have g := supported (zeroData d) i (displace P) e
  rw [hit,←a,←embedded]
  exact g

lemma local_bound (x : Λ) (j : Option Axis) (p : ℕ) :
    Tiny (Layout.data d) (Λ:=Λ) x.val p 2 (displace (site x j)) := by
  obtain ⟨P,k,a⟩ := one_site x j
  rw [←a]
  have i := singleton_subset_iff.mpr x.property
  refine ⟨norm _ (tensor_unit _ k),fun r _ => ?_⟩
  refine ⟨_,(Local.at (Layout.data d) i (displace P)).up (sub_hood i) hood_sub,?_⟩
  rw [embedded,sub_self,norm_zero,zero_mul]
  norm_num

end Gibbs.Pulse
