import Gibbs.Open3.Slope
import Gibbs.Open3.ZField

/-! # Exact incident norm and single-site commutators of the path witnesses -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Open3
variable {d n : ℕ} {Λ E P : Region d} {S₀ : Sample d} {J : ℝ} {x : Site d} {a : Axis}
  {c : Site d → ℂ} {w : ℂ} {t m b r ε : ℝ} {z : ℂ} {P₀ : Paths d}

lemma field_single (i : x ∈ E) (c : Site d → ℂ) :
    field E a c {x} = c x • spin x a := by
  rw [field,Assembly.make,Finset.sum_apply,sum_eq_single_of_mem (⟨x,i⟩ : E) (mem_univ _)]
  · exact Assembly.at_support _
  intro y _ h
  exact Assembly.away (fun e => h (Subtype.ext (singleton_inj.mp e.symm))) _

lemma field_lower (h : Incident Λ (field E a c) J) (i : x ∈ E) (u : x ∈ Λ) : ‖c x‖ ≤ J := by
  have p : ({x} : Region d) ∈ supports Λ :=
    mem_supports.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr u⟩
  have t := (single_le_sum (f := fun X => if x ∈ X then ‖field E a c X‖ else 0)
    (fun _ _ => by dsimp; split <;> simp) p).trans (h x u)
  rwa [if_pos (mem_singleton_self _),field_single i,norm_smul,spin_norm,mul_one] at t

theorem field_exact (i : E ⊆ Λ) (j : E.Nonempty) (w : ℂ) :
    Incident Λ (field E a (fun _ => w)) J ↔ ‖w‖ ≤ J := by
  obtain ⟨x,k⟩ := j
  exact ⟨fun h => field_lower h k (i k),fun h => field_incident ((norm_nonneg _).trans h)
    (fun _ _ => h)⟩

lemma subfield_total (u : E ⊆ Λ) (j : P ⊆ E) (w : ℂ) :
    total Λ (field P 2 (fun _ => w)) =
    total Λ (field E 2 (fun x => if x ∈ P then w else 0)) := by
  rw [cut_z,cut_z,inter_eq_left.mpr u,inter_eq_left.mpr (j.trans u)]
  congr 1
  funext s
  simp only [ite_mul,zero_mul,← sum_filter]
  congr 1
  ext x
  simp only [mem_filter,and_iff_right_of_imp (fun k => j k)]

lemma Transverse.add_z (h : Transverse S₀ E) (P : Region d) (c : Site d → ℝ) :
    Transverse (S₀.change (field P 2 (fun x => c x)) (field_real c)) E := by
  obtain ⟨u,v,t,k,e⟩ := h
  refine ⟨u,fun s => v s + ∑ x ∈ P ∩ S₀.sites, (c x:ℂ)*phase s x,t,k,?_⟩
  rw [Sample.change_energy,e,cut_z,add_right_comm,diagonal_add]
  rfl

theorem Transverse.subfield (h : Transverse S₀ E) (j : P ⊆ E)
    (q : partition (S₀.energy.mat + total S₀.sites (field P 2 (fun _ => w))) = 0) :
    P.Nonempty ∧ ¬ Commute S₀.energy.mat (total S₀.sites (field P 2 (fun _ => w))) := by
  have y : P.Nonempty := by
    by_contra e
    rw [field_zero (j.trans h.1) (fun x i => (e ⟨x,i⟩).elim),add_zero] at q
    exact S₀.energy.partition_ne q
  rw [subfield_total h.1 j] at q ⊢
  exact ⟨y,h.at_zero q⟩

lemma Transverse.site (h : Transverse S₀ E) (i : x ∈ E) :
    ¬ Commute S₀.energy.mat (onsite S₀.sites (⟨x,h.1 i⟩,2)) := by
  have n := h.noncommuting (c := fun y => if y = x then 1 else 0) ⟨x,i⟩ (by simp)
  rw [field_total h.1,sum_eq_single_of_mem (⟨x,i⟩ : E) (mem_univ _)] at n
  · simpa [liftSite] using n
  intro y _ k
  simp [show y.val ≠ x from fun e => k (Subtype.ext e)]

end Gibbs.Open3
