import Magnets.AxisOrder.Center
import Magnets.AxisOrder.Dynamic
import Magnets.Dilution.Upper

/-! # Large retained cubes have exponentially long mixing times in their area -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter
namespace AxisOrder
open Contour
variable {a : Site d} {n : ℕ} {c : ℝ} {r : Anisotropy} {K g : ℝ}

lemma cube_growth (u : 2 ≤ d) (p : 0 < c) (t : ℝ) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, t ≤ c*area d n ∧ M ≤ (n+1)^d ∧
      ((n:ℝ)+1)^d ≤ exp (c*area d n) := by
  have v := (tendsto_pow_const_div_const_pow_of_one_lt d
    (one_lt_exp_iff.mpr p)).comp (tendsto_add_atTop_nat 1)
  have e : Tendsto (fun n => c*area d n) atTop atTop :=
    (volume_tendsto (by omega : 0 < d-1)).const_mul_atTop p
  filter_upwards [v.eventually_le_const zero_lt_one,e.eventually_ge_atTop t,
    eventually_ge_atTop M] with n j k h
  refine ⟨k,h.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)),?_⟩
  change (↑(n+1:ℕ):ℝ)^d / exp c ^ (n+1) ≤ 1 at j
  rw [div_le_iff₀ (by positivity),one_mul,←exp_nat_mul] at j
  push_cast at j
  apply j.trans
  rw [mul_comm _ c]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ p.le
  exact le_self_pow₀ (by simp) (by omega)

def uniform (d R : ℕ) (J : ℝ) : Family d :=
  {S | RangeOn S.sites S.D R ∧ Incident S.sites S.D J}

lemma uniform_bounds (d R : ℕ) (b : 0 ≤ J) : Bounds (uniform d R J) R J :=
  ⟨b,fun _ m => m.1,fun _ m => m.2⟩

lemma weight (r : Anisotropy) (K g : ℝ) (E : Finset (Edge d)) :
    LocalWeights E (coupling d r K g) (fieldValue r g) (|K|+|g|) := by
  cases r
  · exact (axis_weights E K g).1
  exact (axis_weights E K g).2

theorem cube_slow (u : 2 ≤ d) (k : cold d ≤ K) (z : 0 ≤ g) (v : g ≤ ratio d*K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {Λ : Region d} (q : IsCube Λ) {E : Finset (Edge d)}, E ⊆ axial Λ →
    ∀ r : Anisotropy, ∀ {a : Site d}, cube a n ⊆ Λ → axial (cube a n) ⊆ E →
    Lower (easyAxis q E r K g) (exp (c*area d n)) := by
  let J := |K|+|g|
  have b : 0 ≤ J := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let L := strength d 1 J + J
  have p : 0 ≤ L := by unfold L strength; positivity
  obtain ⟨a,t,h,_,y⟩ := dynamic (uniform_bounds d 1 p)
  let c := 1/(8*a)
  have o : 0 < c := by unfold c; positivity
  refine ⟨c,o,?_⟩
  filter_upwards [cube_growth u o t (4*(2*1+1)^d)] with n l
  intro Λ q E m r x s e
  rw [easy_eq]
  let S := magnet q E (coupling d r K g) (fieldValue r g)
  letI : Nonempty Λ := q.nonempty.to_subtype
  have i : S ∈ uniform d 1 L :=
    ⟨magnet_range q (sub_short m) _ _,(magnet_cost q (sub_short m) b
      (weight r K g E).1 _).mono (add_le_add le_rfl (weight r K g E).2)⟩
  have j : S.energy.mat = total Λ (interaction Λ E r K g) := S.energy_mat
  have f : IsCube (cube x n) := ⟨x,n,rfl⟩
  refine @y S i (inferInstanceAs (Nonempty Λ)) (cube x n) f.nonempty s (by rw [cube_card];exact l.2.1)
    (majority_center m j _) _ l.1 ?_ ?_
  · rw [cube_card];push_cast;exact l.2.2
  apply (barrier u m k z v j e).trans_eq
  congr 1
  unfold c
  field_simp

end AxisOrder
end Magnets
