import Gibbs.Open3.Shifted
import Gibbs.Open3.Channels

/-! # The auxiliary tube gases on ordinary two-color flags -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
variable {M : Sensor Λ} {p : Site d → ℂ} {μ : ℂ} {ε : Bool}
  {b : Bits Λ}

def priced (ε : Bool) (Z : Code Λ) (R c n : ℕ) (D P : Region d) (p : Site d → ℂ) :=
  if ε then signedFee Z R c n D P p else fee Z R c n D p

def bias (ε : Bool) (Z : Code Λ) (x : Site d) (b : Bits Λ)
    (R c n : ℕ) (D P : Region d) (p : Site d → ℂ) (μ : ℂ) : Profile Λ :=
  ⟨relax Z x b,P,priced ε Z R c n D P p,fun y s => μ * phase s y⟩

lemma priced_zero : priced ε Z R c n D P p ∅ = 1 := by
  cases ε
  · exact fee_empty
  exact signed_empty

lemma priced_split (h : Remote (grid id R) F G) :
    priced ε Z R c n D P p (F ∪ G) =
      priced ε Z R c n D P p F * priced ε Z R c n D P p G := by
  cases ε
  · exact fee_split h
  exact signed_split h

lemma priced_norm : ‖priced ε Z R c n D P p F‖ = ‖fee Z R c n D p F‖ := by
  cases ε
  · rfl
  exact signed_norm

lemma priced_open (u : priced ε Z R c n D P p F ≠ 0) :
    F ⊆ D ∧ Light Z (grid id R) c n F :=
  fee_open (fun e => u (norm_eq_zero.mp (by rw [priced_norm,e,norm_zero])))

lemma bias_legal (i : Ω ⊆ Λ) (v : x ∉ Ω) :
    (bias ε Z x b R c n D P p μ).Legal Ω R c n := by
  refine ⟨i,?_,priced_zero,fun _ _ _ _ h => priced_split h,?_⟩
  · intro y _ s t e
    exact congrArg (μ * ·) (phase_reads (mem_singleton_self _) e)
  exact fun _ l h => (priced_open h).2.relax (fun j => v (l j)) b

lemma bias_value (s : Bits Λ) :
    (bias ε Z x b R c n D P p μ).value M U s =
      μ ^ (selected P U).card * (M (mask U) s * character (selected P U) s) := by
  simp only [Profile.value,Profile.tags,bias,prod_mul_distrib,prod_const,
    character,Tube.word,mul_left_comm]

lemma bias_weight (M : Sensor Λ) (U : Flags d) :
    (bias ε Z x b R c n D P p μ).weight M U =
      priced ε Z R c n D P p (syndrome P U) *
        (μ ^ (selected P U).card * avg (relax Z x b) (syndrome P U)
          (fun s => M (mask U) s * character (selected P U) s)) := by
  rw [Profile.weight,← avg_mul_left (μ ^ (selected P U).card)]
  exact congrArg (fun f => priced ε Z R c n D P p (syndrome P U) *
    avg (relax Z x b) (syndrome P U) f) (funext (bias_value (ε := ε) (n := n)
      (c := c) (R := R) (D := D) (p := p) (b := b) (Z := Z) (x := x) (P := P) (U := U) (M := M) (μ := μ)))

lemma bias_away (v : c ≤ L) (m : Avoids loc R L U P)
    (h : R ≤ L) :
    (bias true Z x b R c n D P p μ⁻¹).weight M U =
      (bias false Z x b R c n D P p μ).weight M U := by
  have j : selected P U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y e
    exact miss m h y (mem_inter.mp e).2 y (selected_sub e) (near_self _ _)
  have t : signedFee Z R c n D P p (syndrome P U) = fee Z R c n D p (syndrome P U) := by
    rw [signedFee]
    by_cases k : fee Z R c n D p (syndrome P U) = 0
    · rw [k,zero_mul]
    have u := (fee_open k).2.avoid syndrome_sub v (avoids m)
    rw [char_reads u,char_zero,mul_one]
  rw [bias_weight,bias_weight,j,card_empty,pow_zero,pow_zero]
  exact congrArg (· * _) t

lemma bias_norm {q : ℝ} (a : 0 ≤ q) (h : ∀ x ∈ D, ‖p x‖ ≤ q)
    (j : ‖μ ^ (selected P U).card * avg (relax Z x b) (syndrome P U)
      (fun s => M (mask U) s * character (selected P U) s)‖ ≤
      q ^ ((mask U).card + (selected P U).card)) :
    ‖(bias ε Z x b R c n D P p μ).weight M U‖ ≤ q ^ U.card := by
  rw [bias_weight,Complex.norm_mul,priced_norm]
  have r := mul_le_mul (fee_norm (Z := Z) (F := syndrome P U) (R := R) (c := c) (n := n) a h)
    j (norm_nonneg _) (pow_nonneg a _)
  rwa [← pow_add,Nat.add_comm (mask U).card,← Nat.add_assoc,mass_flags] at r

end Gibbs.Open3
