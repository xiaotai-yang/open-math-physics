import Gibbs.Open3.Bias
import Gibbs.Open3.Cone
import Gibbs.Open3.AnalyticGas

/-! # Reality at the origin and holomorphy of the two channel weights -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical ComplexConjugate
namespace Gibbs.Open3
variable {d k n R L c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
  {M : Sensor Λ} {p : Site d → ℂ} {μ : ℂ} {ε : Bool} {b : Bits Λ}

lemma Bright.conjugate {z : ℂ} (h : Bright z) : conj z = z := by
  rw [← show (‖z‖:ℂ) = z from h,Complex.conj_ofReal]

lemma conjugate_char (P : Region d) (s : Bits Λ) :
    conj (character P s) = character P s := by
  rcases sq_eq_one_iff.mp (char_sq P s) with h|h <;> simp [h]

lemma conjugate_priced (a : ∀ x, Bright (p x)) :
    conj (priced ε Z R c n D P p F) = priced ε Z R c n D P p F := by
  have f : Bright (fee Z R c n D p F) := by
    unfold fee
    split
    · exact Bright.prod fun _ _ => a _
    exact Bright.zero
  cases ε
  · exact f.conjugate
  simp only [priced,if_true,signedFee,map_mul,f.conjugate,conjugate_char]

lemma bias_real (a : ∀ x, Bright (p x)) (e : conj μ = μ)
    (m : ∀ W ⊆ Ω, ∀ s, Bright (M W s)) (u : U ⊆ flags Ω) :
    ((bias ε Z x b R c n D P p μ).weight M U).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have q : mask U ⊆ Ω := mask_sub.trans (flags_in u)
  simp only [bias_weight,avg,tally,map_mul,map_pow,map_div₀,Complex.conj_ofReal,map_sum,
    conjugate_priced a,e,conjugate_char,fun s => (m _ q s).conjugate]

lemma bias_diff {N : ℂ → Sensor Λ} {f : ℂ → ℂ} {z : ℂ}
    (e : DifferentiableAt ℂ f z)
    (m : ∀ W ⊆ Ω, ∀ s, DifferentiableAt ℂ (fun w => N w W s) z)
    (u : U ⊆ flags Ω) :
    DifferentiableAt ℂ (fun w => (bias ε Z x b R c n D P p (f w)).weight (N w) U) z := by
  simp only [bias_weight,avg,tally]
  apply DifferentiableAt.const_mul
  apply (e.pow _).mul
  apply DifferentiableAt.div_const
  exact DifferentiableAt.fun_sum fun s _ => (m _ (mask_sub.trans (flags_in u)) s).mul_const _

end Gibbs.Open3
