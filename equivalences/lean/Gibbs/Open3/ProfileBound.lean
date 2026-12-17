import Gibbs.Open3.Profile
import Gibbs.Open3.Tilt

/-! # Absolute estimates without an observable expansion -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
variable {q p v : ℝ}

lemma bound_average (Z : Code Λ) (F : Region d) {w : Bits Λ → ℂ}
    (z : 0 ≤ q) (h : ∀ s, ‖w s‖ ≤ q) : ‖avg Z F w‖ ≤ q := by
  have n := multiplicity_pos Z
  rw [avg,Complex.norm_div,Complex.norm_of_nonneg n.le,div_le_iff₀ n]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => h s).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fiber_bound Z F)) z

namespace Profile
variable {M : Sensor Λ} {H : Profile Λ}

structure Controlled (H : Profile Λ) (M : Sensor Λ) (Ω : Region d) (p v q : ℝ) : Prop where
  cost : ∀ A ⊆ Ω, ‖H.price A‖ ≤ p ^ A.card
  tag : ∀ x ∈ H.paths, ∀ s, ‖H.mark x s‖ ≤ v
  sensor : ∀ A ⊆ Ω, ∀ s, ‖M A s‖ ≤ q ^ A.card

lemma Controlled.bound (h : Controlled H M Ω p v q)
    (a : 0 ≤ v) (b : 0 ≤ q) (i : U ⊆ flags Ω) :
    ‖H.weight M U‖ ≤ p ^ (syndrome H.paths U).card *
      (v ^ (selected H.paths U).card * q ^ (mask U).card) := by
  rw [weight,Complex.norm_mul]
  refine mul_le_mul (h.cost _ (syndrome_sub.trans (flags_in i))) ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (h.cost _ (syndrome_sub.trans (flags_in i))))
  apply bound_average _ _ (mul_nonneg (pow_nonneg a _) (pow_nonneg b _))
  intro s
  rw [value,Complex.norm_mul,mul_comm,tags,Complex.norm_prod]
  refine mul_le_mul ?_ (h.sensor _ (mask_sub.trans (flags_in i)) s)
    (norm_nonneg _) (pow_nonneg a _)
  calc
    _ ≤ ∏ _x ∈ selected H.paths U, v :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun _ j => h.tag _ (mem_inter.mp j).2 _)
    _ = _ := prod_const _

lemma Controlled.uniform (h : Controlled H M Ω q q q) (a : 0 ≤ q) :
    Bound (flags Ω) q (H.weight M) := by
  intro U i
  apply (h.bound a a i).trans_eq
  rw [← pow_add,← pow_add,← Nat.add_assoc,mass_flags]

lemma Controlled.no_marks (h : Controlled H M Ω q v q) (a : 0 ≤ q)
    (b : 0 ≤ v) (i : U ⊆ flags Ω) (w : selected H.paths U = ∅) :
    ‖H.weight M U‖ ≤ q ^ U.card := by
  have e := mass_flags H.paths U
  rw [w,card_empty,Nat.add_zero] at e
  apply (h.bound b a i).trans_eq
  rw [w,card_empty,pow_zero,one_mul,← pow_add,e]

lemma Controlled.mono {p' v' q' : ℝ} (h : Controlled H M Ω p v q)
    (l : 0 ≤ p) (r : 0 ≤ q) (f : p ≤ p') (g : v ≤ v') (j : q ≤ q') :
    Controlled H M Ω p' v' q' :=
  ⟨fun _ i => (h.cost _ i).trans (pow_le_pow_left₀ l f _),
    fun _ i _ => (h.tag _ i _).trans g,
    fun _ i _ => (h.sensor _ i _).trans (pow_le_pow_left₀ r j _)⟩

end Profile
end Gibbs.Open3
