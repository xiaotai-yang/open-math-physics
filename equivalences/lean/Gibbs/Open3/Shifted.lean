import Gibbs.Open3.SmallPrice

/-! # Small-gas weights in a fixed background

The field is split with a fixed real discount γ. For the real field
μ = γ the two possible mark weights are 0 and 2γ/(1-γ).
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
local infixl:64 " ⊻ " => combine
variable {M N J : Sensor Λ} {p : Site d → ℂ} {γ : ℝ} {μ : ℂ} {b : Bits Λ}

def marked (γ : ℝ) (μ : ℂ) (s : Bits Λ) (x : Site d) : ℂ :=
  (γ + μ * phase s x) / (1-γ)

def shifted (M : Sensor Λ) (b : Bits Λ) : Sensor Λ := fun U => translate b (M U)

def normal (Z : Code Λ) (R c n : ℕ) (D P : Region d) (p : Site d → ℂ)
    (γ : ℝ) (μ : ℂ) (b : Bits Λ) : Profile Λ :=
  ⟨Z,P,fee Z R c n D p,fun x s => marked γ μ (s ⊻ b) x⟩

lemma shifted_local (h : Profile.Local M Ω X k) (b : Bits Λ) :
    Profile.Local (shifted M b) Ω X k :=
  fun _ i _ _ l => h _ i _ _ (l.pair (fun _ _ => rfl))

lemma shifted_pair (h : Profile.Pair M N J Ω R) (b : Bits Λ) :
    Profile.Pair (shifted M b) (shifted N b) (shifted J b) Ω R :=
  fun _ i _ j e s => h _ i _ j e (s ⊻ b)

lemma normal_legal (h : Ω ⊆ Λ) :
    (normal Z R c n D P p γ μ b).Legal Ω R c n := by
  refine ⟨h,?_,fee_empty,fun _ _ _ _ l => fee_split l,fun _ _ j => (fee_open j).2⟩
  intro x _ s t m
  have e : Match {x} (s ⊻ b) (t ⊻ b) := m.pair (fun _ _ => rfl)
  exact congrArg (fun u : ℂ => (γ+μ*u)/(1-γ)) (phase_reads (mem_singleton_self _) e)

lemma normal_eval (Z : Code Λ) (R c n : ℕ) (D P : Region d) (p : Site d → ℂ)
    (γ : ℝ) (μ : ℂ) (b : Bits Λ) (M : Sensor Λ) (U : Flags d) :
    (normal Z R c n D P p γ μ b).weight (shifted M b) U =
      fee Z R c n D p (syndrome P U) * avg Z (syndrome P U)
        (translate b (fun s => M (mask U) s * ∏ x ∈ selected P U, marked γ μ s x)) := rfl

lemma mark_sum (z : (γ:ℂ) ≠ 1) (μ : ℂ) (s : Bits Λ) (x : Site d) :
    1 + marked γ μ s x = (1+μ*phase s x) / (1-γ) := by
  have t := sub_ne_zero.mpr z.symm
  rw [marked,eq_div_iff t,add_mul,div_mul_cancel₀ _ t]
  ring

lemma mark_estimate {v : ℝ} (a : 0 ≤ γ) (h : γ < 1) (e : ‖μ‖ ≤ v)
    (s : Bits Λ) (x : Site d) : ‖marked γ μ s x‖ ≤ (γ+v)/(1-γ) := by
  have t : (1:ℂ) - γ = ((1-γ : ℝ) : ℂ) := by simp
  rw [marked,Complex.norm_div,t,Complex.norm_of_nonneg (sub_nonneg.mpr h.le)]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr h.le)
  apply (norm_add_le ..).trans
  rw [Complex.norm_of_nonneg a,Complex.norm_mul,phase_norm,mul_one]
  exact add_le_add le_rfl e

lemma normal_controlled {q v u l : ℝ} (a : 0 ≤ γ) (h : γ < 1) (e : ‖μ‖ ≤ v)
    (f : (γ+v)/(1-γ) ≤ u) (w : 0 ≤ q) (j : ∀ x ∈ D, ‖p x‖ ≤ q)
    (m : ∀ A ⊆ Ω, ∀ s, ‖M A s‖ ≤ l ^ A.card) :
    Profile.Controlled (normal Z R c n D P p γ μ b) (shifted M b) Ω q u l :=
  ⟨fun _ _ => fee_norm w j,
    fun _ _ _ => (mark_estimate a h e _ _).trans f,fun _ i _ => m _ i _⟩

lemma mark_positive (a : 0 ≤ γ) (h : γ < 1) (s : Bits Λ) (x : Site d) :
    (‖marked γ γ s x‖ : ℂ) = marked γ γ s x := by
  obtain ⟨r,i,e⟩ : ∃ r : ℝ, 0 ≤ r ∧ marked γ γ s x = r := by
    rcases zero_or_one (Gauge.spins s x) with j|j
    · refine ⟨(γ+γ)/(1-γ),div_nonneg (add_nonneg a a) (sub_nonneg.mpr h.le),?_⟩
      simp [marked,phase,j]
    · exact ⟨0,le_rfl,by simp [marked,phase,j]⟩
  rw [e,Complex.norm_of_nonneg i]

lemma profile_reads (i : U ⊆ flags Λ) (m : Profile.Local M Λ X k) :
    Reads (window Λ (cell U) X k) (fun s =>
      M (mask U) s * ∏ x ∈ selected P U, marked γ μ s x) := by
  intro s t h
  have u := m _ (mask_sub.trans (flags_in i)) _ _ (h.shrink
    (union_subset (window_mask _ _ _ _) subset_union_right))
  dsimp only
  rw [u]
  refine congrArg (_ * ·) (prod_congr rfl fun x j => ?_)
  rw [marked,marked,phase_reads (mem_union_left X (sub_hood (flags_in i) (selected_sub j))) h]

end Gibbs.Open3
