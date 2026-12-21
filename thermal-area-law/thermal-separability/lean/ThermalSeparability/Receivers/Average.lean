import ThermalSeparability.Receivers.Indexed
import ThermalSeparability.Recovery.Bilateral

/-! The average of the chosen marginals is close to a single
separable state. Each receiver may use its own local processing of
the reference. -/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W E X Y : Type} [Fintype R] [Fintype W] [Fintype E] [Fintype X] [Fintype Y]
  [DecidableEq R] [DecidableEq W] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  {n d : ℕ} {q h : ℝ}


def mixture (S : Fin (n+1) → State X) :=
  ((↑(n+1:ℕ):ℝ)⁻¹) • ∑ i, (S i).mat

theorem mix_state (S : Fin (n+1) → State X) : mixture S ∈ densities X := by
  have a : (0:ℝ) < (n+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have e : ∑ _i : Fin (n+1), (↑(n+1:ℕ):ℝ)⁻¹ = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ a.ne']
  unfold mixture
  erw [Finset.smul_sum]
  exact (convex_densities _).sum_mem (fun _ _ => by positivity) e (fun i _ => ⟨S i,rfl⟩)

def average (S : Fin (n+1) → State X) := (mix_state S).choose

theorem average_mat (S : Fin (n+1) → State X) :
    (average S).mat = ((↑(n+1:ℕ):ℝ)⁻¹) • ∑ i, (S i).mat := (mix_state S).choose_spec

theorem average_ppt (ρ : State (R × (Fin (n+1) → Y))) (S : Fin (n+1) → State (X × Y))
    (pullback : ∀ M : Op (X × Y), Admissible M → ∀ h, productBound M h → ∀ i,
      ∃ P : Op (R × Y), Admissible P ∧ productBound P h ∧
        ((receiver ρ i).mean P).re = ((S i).mean M).re) :
    PPTApprox (average S) (√(80 * mutualInfo ρ / (n+1))) := by
  apply upper_from_products
  intro M hm h hh
  choose P hp hP eq using pullback M hm h hh
  let q := advantage ((average S).mean M).re h
  obtain ⟨g,hg,k⟩ := panel (d:=Fintype.card Y) (fun i => mark (P i) q h)
    (fun i => Family.leaf _ _ _ le_rfl (hp i) (hP i) (le_max_left _ _))
  have t : mark M q h (average S).mat ≤ 80 * mutualInfo ρ / (n+1) := by
    have kp : mark M q h (average S).mat = ((↑(n+1:ℕ):ℝ)⁻¹) * g ρ.mat := by
      rw [average_mat,map_smul,map_sum,smul_eq_mul,k]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← show (receiver ρ i).mat = read R (slot Y i) ρ.mat from part_mat _ _,
        mark_value,mark_value,eq]
    rw [kp,inv_mul_eq_div,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (monogamy hg ρ) (by positivity)
  unfold q at t
  rw [mark_opt] at t
  exact (le_max_right _ _).trans (le_sqrt_of_sq_le t)

theorem pairs (ρ : State ((Fin (n+1) → X) × (Fin (n+1) → Y))) :
    PPTApprox (average (fun i => partL (receiver ρ i) (slot X i)))
      (√(80*mutualInfo ρ / (n+1))) := by
  apply average_ppt ρ
  intro M hm h hh i
  refine ⟨upload Y (slot X i) M,upload_admissible _ hm,upload_bound _ hh,?_⟩
  rw [State.mean,State.mean,partL_mat,readL_pairing]

end ThermalSeparability.Receivers
