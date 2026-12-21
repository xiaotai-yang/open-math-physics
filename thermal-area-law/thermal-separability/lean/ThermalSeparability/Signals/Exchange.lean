import ThermalSeparability.Signals.Turn

/-! Approximate commutation throughout the long time window. The
factor from the propagation time costs half the spatial exponent. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b ε : ℝ}
  {ρ : State Λ.Config}

open JointAreaLaws.Box.Window Strip
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {F : I → Op Λ.Config} {G : J → Op Λ.Config} {q B K t T : ℝ}
  (P : Strip Λ A C l p)

def reach (D R : ℕ) := 4*volumeCost D R*3^D

theorem reach_pos (D R : ℕ) : 0 < reach D R := by
  have := zero_lt_one.trans_le (volume_one D R)
  unfold reach; positivity

theorem spatial_price {v z : ℝ} (h : v ≤ z) :
    v*exp (-z) ≤ 2*exp (-(z/2)) := by
  apply (mul_le_mul_of_nonneg_right
    (show v ≤ 2*exp (z/2) by linarith [add_one_le_exp (z/2)]) (exp_pos (-z)).le).trans_eq
  rw [mul_assoc,←exp_add,show z/2 + -z = -(z/2) by ring]

omit [Fintype I] [DecidableEq I] in
theorem exchange (H : Λ.Local R b) (hr : 0 < R) (hb : 0 < b)
    (h : Λ.Gap C A r) (hd : R < r) (dis : Disjoint A C) (hw : Λ.boundary C ≤ p*3^D)
    (ht : speed D d R * b * |t| ≤ (r:ℝ)/R)
    (ha : InRegion A F) (hc : InRegion C G) (hg : Iso G)
    {Z : J → Op Λ.Config} (he : Columns.size H.σ (Z-G) ≤ ε)
    (hv : reach D R * p * exp (-((r:ℝ)/R/2)) ≤ ε) :
    Exchange H.σ F (forward H.σ t Z) (2*ε) := by
  let V := inside H Aᶜ t
  have hs : Λ.Supported Aᶜ V := inside_supported _ _ _
  have hk : C ⊆ Aᶜ := fun _ hi => mem_compl.mpr (disjoint_right.mp dis hi)
  have hm : InRegion Aᶜ (rotate V G) :=
    fun i => (hs.mul ((hc i).mono hk)).mul hs.star
  refine ⟨rotate V G,hg.rotate (inside_unit _ _ _),ha.comm hm disjoint_compl_right,?_⟩
  rw [two_mul]
  apply (triangle _ _ (forward H.σ t G) _).trans
  apply add_le_add ((forward_error H.E.faithful Z G _).trans_le he)
  apply (size_op _ _).trans
  rw [col_sub]
  apply (columns H hr hb h hd ht G hc).trans
  have a := zero_lt_one.trans_le (volume_one D R)
  have v := speed_pos D R Λ.size_pos
  have g : (Λ.boundary C:ℝ) ≤ p*(3:ℝ)^D := by exact_mod_cast hw
  apply (mul_le_of_le_one_right (by positivity) hg.contract).trans
  apply le_trans _ hv
  rw [neg_div]
  calc
    _ ≤ 2*(volumeCost D R*(p*(3:ℝ)^D)*(2*exp (-((r:ℝ)/R/2)))) := by
      have h' := spatial_price ht
      gcongr
    _ = _ := by unfold reach;ring

end ThermalSeparability.Signals
