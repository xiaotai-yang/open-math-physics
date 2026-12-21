import JointAreaLaws.Markov
import JointAreaLaws.RealTimeLaw

/-!
Endpoint conventions for the manuscript. Conditional information is
zero if either outer region is empty. A certified lower bound on the
separation may be used instead of an exactly attained distance.
-/
noncomputable section
namespace JointAreaLaws
open Real Gibbs Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator

namespace Box
variable {D d : ℕ} {Λ : Box D d} {A C : Λ.Region}

@[simp] theorem region_univ (ρ : State Λ.Config) : Λ.regionEntropy ρ univ = S ρ := by
  haveI : Subsingleton (Λ.Basis (univᶜ : Λ.Region)) := by
    constructor
    intro x y;funext i;exact False.elim (mem_compl.mp i.property (mem_univ i.val))
  letI : Unique (Λ.Basis (univᶜ : Λ.Region)) := ⟨⟨fun _ => 0⟩,fun _ => Subsingleton.elim _ _⟩
  let e := (Equiv.prodUnique (Λ.Basis univ) (Λ.Basis (univᶜ : Λ.Region))).symm.trans
    (Λ.split univ)
  have he : (Λ.reduce ρ univ).mat = (ρ.relabel e).mat := by
    rw [reduce,left_mat,onCut,State.relabel_mat,State.relabel_mat]
    ext i j;rw [matPtrace2,Fintype.sum_unique];rfl
  exact (S_congr he).trans (S_relabel ρ e)

@[simp] theorem empty_cmi (ρ : State Λ.Config) (C : Λ.Region) : Λ.cmi ρ ∅ C = 0 := by
  simp [cmi]
@[simp] theorem cmi_empty (ρ : State Λ.Config) (A : Λ.Region) : Λ.cmi ρ A ∅ = 0 := by
  simp [cmi]

theorem attained (ha : A.Nonempty) (hc : C.Nonempty) : ∃ r,Λ.Gap A C r := by
  obtain ⟨⟨x,y⟩,h,hmin⟩ := exists_min_image (A ×ˢ C)
    (fun z => Λ.distance z.1 z.2) (ha.product hc)
  obtain ⟨hx,hy⟩ := mem_product.mp h
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,fun u hu v hv => hmin (u,v) (mem_product.mpr ⟨hu,hv⟩)⟩

end Box

theorem conditional_separation (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ M c : ℝ,0 < M ∧ 0 < c ∧ ∀ b : ℝ,0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b)
      (A C : Λ.Region) (r : ℕ),Disjoint A C → (∀ x ∈ A,∀ y ∈ C,r ≤ Λ.distance x y) →
      ∀ ρ : State Λ.Config,Λ.cmi ρ A C ≤ ρ.entropy H.σ +
        M * Λ.boundary A * √(1+b) * decay b c r := by
  obtain ⟨M,c,hM,hc,he⟩ := conditional_mutual_information D d R hR
  refine ⟨M,c,hM,hc,?_⟩
  intro b hb Λ H A C r hd hr ρ
  have hn : 0 ≤ ρ.entropy H.σ + M * Λ.boundary A * √(1+b) * decay b c r :=
    add_nonneg (ρ.entropy_nonneg _ H.E.faithful) (by unfold decay;positivity)
  obtain e|ha := A.eq_empty_or_nonempty
  · rw [e,Box.empty_cmi];simpa [e] using hn
  obtain e|hz := C.eq_empty_or_nonempty
  · rw [e,Box.cmi_empty];exact hn
  obtain ⟨k,hk⟩ := Box.attained ha hz
  obtain ⟨x,hx,y,hy,hxy⟩ := hk.1
  have hu : r ≤ k := (hr _ hx _ hy).trans_eq hxy
  apply (he b hb Λ H A C k hd hk ρ).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by positivity)];linarith)
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hc.le))

theorem thermal_log (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K : ℝ,0 < K ∧ ∀ b : ℝ,0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b)
      (A : Λ.Region) (x : ℝ),0 < x → x ≤ 1 →
      log (projective (1/x) (Λ.across A (H.power x))) ≤
        K * Λ.boundary A * scale (b*x) := by
  obtain ⟨K,hK,he⟩ := thermal_area_law D d R hR
  refine ⟨K,hK,?_⟩
  intro b hb Λ H A x hx hu
  have hp : 0 ≤ projective (1/x) (Λ.across A (H.power x)) :=
    le_csInf (costs_nonempty _ _) fun _ h => by
      obtain ⟨I,_,L,M,_,rfl⟩ := h
      exact sum_nonneg fun _ _ => mul_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)
  rcases hp.eq_or_lt with hz|hz
  · rw [← hz,log_zero]
    exact mul_nonneg (by positivity) (scale_nonneg (by positivity))
  exact (log_le_iff_le_exp hz).mpr (he b hb Λ H A x hx hu)

end JointAreaLaws
