import JointAreaLaws.Lower.Balance
import JointAreaLaws.Lower.Hamiltonian
import JointAreaLaws.Lower.Cost
import JointAreaLaws.Lower.RegisterBound

/-! Unweight physical vectors on the code subspace. The data is a
single Hilbert-space-valued amplitude at each clock configuration. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Equiv Real Finset

abbrev Wave (m n : ℕ) := EuclideanSpace ℂ (Data m n)
variable {m n : ℕ}

def action (e : Fin n) (w : Wave m n) : Wave m n :=
  WithLp.toLp 2 (fun d => -w (Cmd.gate e true d))

theorem action_iso (e : Fin n) : Isometry (action (m := m) e) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm_sub,dist_eq_norm_sub,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp (Cmd.gate e true) (fun d => ‖(u-v) d‖^2)]
  refine sum_congr rfl fun d _ => ?_
  change ‖-u _ - -v _‖^2 = ‖u _ - v _‖^2
  rw [neg_sub_neg,norm_sub_rev]

theorem action_formula (e : Fin n) (w : Wave m n) (b : Bool) (d : Data m n) :
    ((if b then action e else id) w) d = Rule.phase b * w (Cmd.gate e b d) := by
  cases b
  · simp [Rule.phase,Cmd.gate]
  · simp [Rule.phase,action]

variable [NeZero m]

def lookup (v : Space m n → ℂ) (x : World m n) (d : Data m n) :=
  v (physical m n (encode (d,x)))

def amplitudes (v : Space m n → ℂ) (x : World m n) : Wave m n :=
  WithLp.toLp 2 (fun d => (√(wt x) : ℂ)⁻¹ * lookup v x d)

variable (v : Space m n → ℂ)

theorem amplitudes_spec (x : World m n) (d : Data m n) :
    lookup v x d = (√(wt x) : ℂ) * amplitudes v x d := by
  have h : (√(wt x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (wt_pos _)).ne'
  change lookup v x d = _ * (_⁻¹ * lookup v x d)
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem lookup_code (p : Good m n) : v (code m n p) = lookup v p.1.val p.2 := rfl

namespace Cmd

def diff (V : World m n → Wave m n) (e : Fin n) (g : Cmd m) (x : World m n) :=
  V x - (if twist (x e) g then action e else id) (V (g.applyAt x e))

theorem device_diff (e : Fin n) (g : Cmd m) (p : Good m n) :
    (g.device e).difference v (code m n p) =
    (conduct p.1.val e g : ℂ) * diff (amplitudes v) e g p.1.val p.2 := by
  rw [Rule.map_difference _ (device_maps e g)]
  let x := p.1.val
  change (scale (x e) g:ℂ) * lookup v x p.2 - Rule.phase (twist (x e) g) *
    ((scale ((g.applyAt x e) e) g : ℂ) * lookup v (g.applyAt x e) (gate e (twist (x e) g) p.2)) =
    (conduct x e g : ℂ) * diff (amplitudes v) e g x p.2
  rw [amplitudes_spec,amplitudes_spec,diff,PiLp.sub_apply,action_formula,
    ← mul_assoc,← mul_assoc (scale ((g.applyAt x e) e) g : ℂ),← Complex.ofReal_mul,← Complex.ofReal_mul]
  change (conduct x e g : ℂ) * _ -
    _ * ((conduct (g.applyAt x e) e g : ℂ) * _) = _
  rw [conduct_move];ring

theorem device_sum (e : Fin n) (g : Cmd m) :
    ∑ x ∈ legal m n, conduct x e g ^ 2 * ‖diff (amplitudes v) e g x‖^2 ≤
      form (g.device e).term v := by
  rw [Rule.term_form]
  calc
    _ = ∑ p : Good m n, ‖(g.device e).difference v (code m n p)‖^2 := by
      rw [Fintype.sum_prod_type,Finset.sum_subtype (legal m n) (p := fun x => x ∈ legal m n)
        (fun _ => Iff.rfl)]
      refine sum_congr rfl fun x _ => ?_
      simp only [EuclideanSpace.norm_sq_eq,device_diff,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,mul_sum]
    _ ≤ _ := sum_embed (code m n) (fun _ => sq_nonneg _) (fun _ _ => mem_univ _)
      (code m n).injective.injOn (fun _ _ => le_rfl)

end Cmd
end JointAreaLaws.Lower.Tape
