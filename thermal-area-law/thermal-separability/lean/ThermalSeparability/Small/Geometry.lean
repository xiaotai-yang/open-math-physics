import ThermalSeparability.Small.Reverse

/-! The only width cost in this branch is the boundary of the
neighborhood of the smaller end. It is paid from the spatial
exponential, independently of the temperature. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

open JointAreaLaws.Box.Window
variable {i j n N : ℕ} {c K U q : ℝ}

theorem neighborhood (dis : Disjoint A C) (gap : Λ.Gap A C r) (hr : 4 ≤ r) :
    ∃ G : Λ.Region, ∃ i j : ℕ,
      Disjoint A G ∧ C ⊆ G ∧ Λ.Gap A G i ∧ Λ.Gap Gᶜ C j ∧
      r ≤ 4*i ∧ r ≤ 4*j ∧ Λ.boundary Gᶜ ≤ A.card*(2*r+1)^D*3^D := by
  obtain ⟨P⟩ := distance_strip gap (gap_pos dis gap) ((2*r+1)^D)
    (fun k _ hk z _ => ((card_le_card (sphere_ball Λ z k)).trans (Λ.ball_card _ _)).trans
      (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨x,hx,y,hy,_⟩ := gap.1
  have h : r/2 ≤ r-1 := by omega
  obtain ⟨i,hi,e⟩ := Signals.gap_start P ⟨x,hx⟩ ⟨y,hy⟩ h
  obtain ⟨j,hj,k⟩ := Canonical.gap_end P (i:=r/2) ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨(P.front (r/2))ᶜ,i,j,P.disjoint_end _,P.end_outside h,gap_flip hi,
    by rwa [compl_compl],by omega,by omega,?_⟩
  rw [compl_compl]
  exact (P.front_edge (by omega) h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))))

def sizeRate (d n : ℕ) := 2 * log (d:ℝ) * n

theorem size_pos (n : ℕ) (hd : 1 ≤ d) : 0 ≤ sizeRate d n := by
  have e := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  unfold sizeRate;positivity

theorem dim (Λ : Box D d) (A : Λ.Region) :
    (Fintype.card (Λ.Basis A):ℝ)^2 ≤ exp (sizeRate d A.card) := by
  rw [←log_le_iff_le_exp (by positivity),log_pow]
  unfold sizeRate
  rw [Nat.cast_ofNat]
  linarith [log_dim_bound Λ A]

def overhead (D d R : ℕ) := 2*volumeCost D R*3^D*3^D*speed D d R

theorem overhead_pos (D R : ℕ) (hd : 1 ≤ d) : 0 < overhead D d R := by
  have := speed_pos D R hd
  have := zero_lt_one.trans_le (volume_one D R)
  unfold overhead;positivity

theorem boundary_price (H : Λ.Local R b) (hb : 1 ≤ b) (hb' : b ≤ r) (hn : n ≤ r)
    (hv : Λ.boundary Gᶜ ≤ n*(2*r+1)^D*3^D) :
    travel H G j ≤ overhead D d R * (r:ℝ)^(D+2) * exp (-(j:ℝ)/R) := by
  have v := speed_pos D R Λ.size_pos
  have a := zero_lt_one.trans_le (volume_one D R)
  have g : (Λ.boundary Gᶜ:ℝ) ≤ r*(3*(r:ℝ))^D*3^D := by
    have hv' : (Λ.boundary Gᶜ:ℝ) ≤ n*(2*(r:ℝ)+1)^D*3^D := by exact_mod_cast hv
    apply hv'.trans
    gcongr
    linarith
  unfold travel
  calc
    _ ≤ 2*volumeCost D R*(r*(3*(r:ℝ))^D*3^D) *
        (speed D d R*(r:ℝ))*exp (-(j:ℝ)/R) := by gcongr
    _ = _ := by unfold overhead;rw [mul_pow,pow_add];ring

end ThermalSeparability.Small
