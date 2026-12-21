import JointAreaLaws.Process.Recover

/-! Sequential optimization of removal patterns. The surplus is charged to the last updated site in each nonempty pattern. -/
noncomputable section
namespace JointAreaLaws.Flags
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] {p : ℝ}
abbrev Weights (I : Type) := Finset I → ℝ

def mass (f : Weights I) := ∑ F,f F
def surplus (f : Weights I) (s : Finset I) := ∑ F ∈ s.powerset.erase ∅, f F
def marked (i : I) := univ.filter (fun F : Finset I => i ∈ F)

structure Reset (i : I) (f g : Weights I) (p : ℝ) : Prop where
  keep : ∀ F,i ∉ F → g F = f F
  before : ∀ F,0 ≤ f F
  after : ∀ F,0 ≤ g F
  cost : ∑ F ∈ marked i,g F ≤ p * ∑ F ∈ (marked i)ᶜ,f F

theorem surplus_all (f : Weights I) : surplus f univ = mass f - f ∅ := by
  rw [surplus,powerset_univ,mass,← sum_erase_add _ f (mem_univ ∅),add_sub_cancel_right]

theorem Reset.growth {i : I} {f g : Weights I} (h : Reset i f g p) (hp : 0 ≤ p) :
    mass g ≤ (1+p)*mass f ∧ ∑ F ∈ marked i,g F ≤ p*mass f := by
  have hm : ∑ F ∈ (marked i)ᶜ,f F ≤ mass f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => h.before _)
  have hc := h.cost.trans (mul_le_mul_of_nonneg_left hm hp)
  refine ⟨?_,hc⟩
  rw [mass,← sum_add_sum_compl (marked i) g,one_add_mul,add_comm (mass f)]
  refine add_le_add hc ((sum_congr rfl ?_).le.trans hm)
  exact fun F hF => h.keep _ (by simpa [marked] using hF)

theorem Reset.account {i : I} {f g : Weights I} (h : Reset i f g p) (hp : 0 ≤ p)
    (s : Finset I) : surplus g (insert i s) ≤ p*mass f + surplus f s := by
  let A := (insert i s).powerset.erase ∅
  have hu : surplus g (insert i s) =
      (∑ F ∈ A with i ∈ F,g F) + ∑ F ∈ A with i ∉ F,g F := (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hu]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => h.after _).trans
    (h.growth hp).2) ?_
  · intro F hF
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hF).2⟩
  have he : ∑ F ∈ A with i ∉ F,g F = ∑ F ∈ A with i ∉ F,f F :=
    sum_congr rfl fun _ hF => h.keep _ (mem_filter.mp hF).2
  rw [he,surplus]
  apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => h.before _
  intro F hF
  obtain ⟨hm,hi⟩ := mem_filter.mp hF
  obtain ⟨hn,hs⟩ := mem_erase.mp hm
  exact mem_erase.mpr ⟨hn,mem_powerset.mpr fun j hj =>
    (mem_insert.mp (mem_powerset.mp hs hj)).resolve_left (fun e => hi (e ▸ hj))⟩

structure Rule (f : X → Weights I) (good : X → Prop) (step : X → I → X) (p : ℝ) : Prop where
  nn : 0 ≤ p
  pos : ∀ x,good x → ∀ F,0 ≤ f x F
  safe : ∀ x,good x → ∀ i,good (step x i)
  reset : ∀ x,good x → ∀ i,Reset i (f x) (f (step x i)) p

namespace Rule

variable {f : X → Weights I} {good : X → Prop} {step : X → I → X}
    (h : Rule f good step p) {x : X}

include h

theorem run (L : List I) (hx : good x) (s : Finset I) :
    let y := L.foldl step x
    good y ∧ f y ∅ = f x ∅ ∧
      surplus (f y) (L.toFinset ∪ s) ≤ ((1+p)^L.length-1)*mass (f x)+surplus (f x) s := by
  induction L generalizing x s with
  | nil => simp [hx]
  | cons i L ih =>
    have hg := h.reset x hx i
    obtain ⟨ha,hb,hc⟩ := ih (h.safe x hx i) (insert i s)
    simp only [List.foldl_cons,List.toFinset_cons,List.length_cons]
    refine ⟨ha,hb.trans (hg.keep _ (by simp)),?_⟩
    rw [show insert i L.toFinset ∪ s = L.toFinset ∪ insert i s by ext; simp]
    have hh := sub_nonneg.mpr (one_le_pow₀ (n := L.length) (le_add_of_nonneg_right h.nn))
    exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (hg.growth h.nn).1 hh)
      (hg.account h.nn s)).trans_eq (by rw [pow_succ];ring))

theorem sweep (L : List I) (hl : ∀ i,i ∈ L) (hx : good x) :
    let y := L.foldl step x
    good y ∧ f y ∅ = f x ∅ ∧ mass (f y) ≤ f x ∅ + ((1+p)^L.length-1)*mass (f x) := by
  obtain ⟨ha,hb,hc⟩ := h.run L hx ∅
  have he : L.toFinset = univ := by ext;simp [hl]
  rw [he,union_empty,surplus_all,hb,show surplus (f x) ∅ = 0 by simp [surplus]] at hc
  exact ⟨ha,hb,by linarith⟩

end Rule


end JointAreaLaws.Flags
