import Magnets.Signal.Prepare

/-! # A maximal packing and the sum of its local probes -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

lemma pack (Λ : Region d) (r : ℕ) :
    ∃ D : Finset Λ, Separated r D ∧ (Λ.card:ℝ) ≤ D.card * vol d (r+r) := by
  classical
  let F := (univ : Finset (Finset Λ)).filter (Separated r)
  have e : (∅ : Finset Λ) ∈ F := mem_filter.mpr ⟨mem_univ _,by simp [Separated]⟩
  obtain ⟨D,m,k⟩ := exists_max_image F Finset.card ⟨∅,e⟩
  have p := (mem_filter.mp m).2
  refine ⟨D,p,?_⟩
  have c : Λ ⊆ D.biUnion (fun x => ball x.val (r+r)) := by
    intro y hy
    let z : Λ := ⟨y,hy⟩
    by_contra h
    have f (x) (a : x ∈ D) : ¬Near (r+r) x.val z.val :=
      fun l => h (mem_biUnion.mpr ⟨x,a,mem_ball.mpr l⟩)
    have b : z ∉ D := fun a => f z a (near_self _ _)
    refine (card_lt_card (ssubset_insert b)).not_ge (k _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
    intro x hx w hw ne t
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hw with rfl|hw
    · exact ne rfl
    · exact f _ hw t.symm
    · exact f _ hx t
    · exact p _ hx _ hw ne t
  have b := (card_le_card c).trans card_biUnion_le
  simp only [ball_card,sum_const,smul_eq_mul] at b
  rw [← vol_cast]
  exact_mod_cast b

variable (D : Finset S.sites) (P : ∀ x, Probe S x)

def bank := ∑ x ∈ D, (P x).obs

lemma bank_herm : (bank D P).IsHermitian := by
  rw [IsHermitian,bank,conjTranspose_sum]
  exact sum_congr rfl fun i _ => (P i).refl.herm.eq

lemma bank_center : S.target.mean (bank D P) = 0 := by
  rw [bank,← State.meanMap_apply,map_sum]
  exact sum_eq_zero fun i _ => (P i).centered

namespace Cone
variable (k : Cone d R J) (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
include hr hj

lemma oscillation (ht : 0 ≤ t) (i : Site d) (hi : i ∈ S.sites) :
    ‖osc S.sites i (flow S.sampler t (bank D P))‖ ≤ 8 * exp (4*k.M*t) * k.K := by
  rw [bank,map_sum,map_sum]
  refine (norm_sum_le _ _).trans ?_
  have q : ∑ x ∈ D, Gibbs.decay k.a (singleton_nonempty i) x.val ≤ k.K := by
    rw [← sum_image (f := fun x => Gibbs.decay k.a (singleton_nonempty i) x)
      (g := Subtype.val) (by exact Subtype.val_injective.injOn)]
    exact k.sum i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 8 * exp (4*k.M*t)))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [decay_sym]
  exact k.moves hr hj (P x) ht i hi

lemma bank_signal {r : ℕ} (p : Separated r D) (ht : 0 ≤ t)
    (u : k.T * exp (-(k.a/2)*r) * (8 * exp (4*k.M*t)) ≤ exp (-J - k.rate*t) / 8) :
    ∃ (P : ∀ x, Probe S x), (D.card:ℝ) * (exp (-J - k.rate*t)/4) ≤
      ‖flow S.sampler t (bank D P)‖ := by
  choose P ρ h using k.positive hr hj ht
  obtain ⟨σ,m⟩ := prepare (fun x : S.sites => hood S.sites {x.val} r)
    (fun _ => hood_sub) ρ D p.patches
  refine ⟨P,le_trans ?_ ((Complex.re_le_norm _).trans (σ.mean_bound _))⟩
  rw [bank,map_sum,← State.meanMap_apply,map_sum,Complex.re_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨B,b⟩ := k.tail (by positivity) (k.moves hr hj (P x) ht) r
  have a (τ : State S.Space) := (τ.mean_bound _).trans (b.trans u)
  have i := (Complex.re_le_norm _).trans (a (ρ x))
  have j := (Complex.abs_re_le_norm _).trans (a σ)
  rw [State.mean_diff,Complex.sub_re] at i j
  rw [State.meanMap_apply]
  rw [m x hx B] at j
  linarith [h x,(abs_le.mp j).1]

end Cone
end Magnets
