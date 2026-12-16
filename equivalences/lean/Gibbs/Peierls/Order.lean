import Gibbs.Peierls.Probability
import Mathlib.Tactic.FieldSimp

/-!
# A macroscopic correlation between two one-site projections

Spin reversal makes each one-site projection have mean one half.
The Peierls estimate controls the probability that they disagree.
-/
noncomputable section
namespace Gibbs.Peierls
open Finset Real
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {f : Ω → Spins n}

def reverse (σ : Spins n) : Spins n := toggle σ (fun _ => true)

@[simp] lemma reverse_apply (σ : Spins n) (x : Vertex n) : reverse σ x = !(σ x) := by
  simp [reverse,toggle]

@[simp] lemma reverse_weight (σ : Spins n) : weight (reverse σ) = weight σ := by
  have h : walls (reverse σ) = walls σ := by
    ext e
    rw [wall_iff,wall_iff]
    simp
  rw [weight,weight,h]

def spin (b : Bool) : ℝ := if b then -1 else 1
def up (b : Bool) : ℝ := if b then 0 else 1

lemma spin_abs (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]
lemma spin_reverse (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]
lemma up_reverse (b : Bool) : up (!b) = 1-up b := by cases b <;> simp [up]

def mass (f : Ω → Spins n) : ℝ := ∑ ω, weight (f ω)
def raw (f : Ω → Spins n) (a : Spins n → ℝ) : ℝ := ∑ ω, weight (f ω) * a (f ω)
def avg (f : Ω → Spins n) (a : Spins n → ℝ) : ℝ := raw f a / mass f

lemma FlipSymmetry.reverse_sum (h : FlipSymmetry f) (a : Spins n → ℝ) :
    raw f (fun σ => a (reverse σ)) = raw f a := by
  obtain ⟨g,p⟩ := h (fun _ => true)
  have b (ω) : f (g ω) = reverse (f ω) := p ω
  have u := g.sum_comp (fun ω => weight (f ω) * a (f ω))
  simp only [b,reverse_weight] at u
  exact u

lemma FlipSymmetry.odd (h : FlipSymmetry f) (a : Spins n → ℝ)
    (k : ∀ σ, a (reverse σ) = -a σ) : raw f a = 0 := by
  have w := h.reverse_sum a
  simp only [raw,k,mul_neg,sum_neg_distrib] at w
  unfold raw
  linarith

lemma FlipSymmetry.up_raw (h : FlipSymmetry f) (v : Vertex n) :
    raw f (fun σ => up (σ v)) = mass f / 2 := by
  have u := h.reverse_sum (fun σ => up (σ v))
  simp only [raw,reverse_apply,up_reverse,mul_sub,mul_one,sum_sub_distrib] at u
  unfold raw mass
  linarith

variable [Nonempty Ω]

lemma mass_pos (f : Ω → Spins n) : 0 < mass f :=
  sum_pos (fun _ _ => weight_pos _) univ_nonempty

lemma FlipSymmetry.up_avg (h : FlipSymmetry f) (v : Vertex n) :
    avg f (fun σ => up (σ v)) = 1/2 := by
  rw [avg,h.up_raw]
  have := mass_pos f
  field_simp

lemma FlipSymmetry.ordered (h : FlipSymmetry f) (i : Index n) :
    7/16 ≤ avg f (fun σ => up (σ (0,0)) * up (σ (i,0))) := by
  have b (σ : Spins n) :
      weight σ * up (σ (0,0)) - disagree i σ ≤ weight σ * (up (σ (0,0))*up (σ (i,0))) := by
    have := weight_pos σ
    unfold disagree up
    cases σ (0,0) <;> cases σ (i,0) <;> simp
    linarith
  have k := sum_le_sum (s := univ) (fun ω _ => b (f ω))
  rw [sum_sub_distrib] at k
  have z := peierls h i
  have p := h.up_raw (0,0)
  rw [avg,le_div_iff₀ (mass_pos f)]
  unfold raw at p ⊢
  change _ ≤ 1/64 * mass f at z
  linarith [mass_pos f]

end Gibbs.Peierls
