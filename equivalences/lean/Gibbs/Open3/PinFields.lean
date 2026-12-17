import Gibbs.Open3.Laws

/-!
# Field sites that land on pins of the open cut

On these sites the mark and the check share the same qubit. The field
factor can be absorbed into the check activity and a common scalar.
The new price is smaller for positive real fields.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

def pinRate (μ : ℂ) := (1-μ)/(1+μ)
def pinPrice (P : Region d) (μ : ℂ) (p : Site d → ℂ) (x : Site d) :=
  p x * (if x ∈ P then pinRate μ else 1)
def pinScale (Z : Code Λ) (P : Region d) (μ : ℂ) := (1+μ)^(P ∩ Z.cells).card

def FieldPins (Z : Code Λ) (P : Region d) :=
  ∀ x ∈ P ∩ Z.cells, ∀ s, x ∈ Z.read s ↔ Gauge.spins s x ≠ 0

lemma FieldPins.of_degree {W V : Forms.Box d} {I : Finset (Fin d)}
    (p : Pins W V I D Λ) (f : ∀ x ∈ P, Forms.degree I x = 1) :
    FieldPins (soft W I D Λ) P := by
  intro x i s
  have a := f _ (mem_inter.mp i).1
  rcases mem_union.mp (mem_inter.mp i).2 with j|j
  · have e := (mem_filter.mp j).2.2
    omega
  exact p.read_pin (mem_inter.mp j).2

lemma pin_one (h : FieldPins Z P) (j : 1+μ ≠ 0) (s : Bits Λ) (i : x ∈ P ∩ Z.cells) :
    1 + μ * phase s x = (1+μ) * (if x ∈ Z.read s then pinRate μ else 1) := by
  by_cases v : x ∈ Z.read s
  · rw [if_pos v,phase,sign,if_neg ((h _ i s).mp v),pinRate,mul_div_cancel₀ _ j]
    ring
  rw [if_neg v,phase,sign,if_pos (not_ne_iff.mp (mt (h _ i s).mpr v)),mul_one,mul_one]

lemma pin_prod (h : FieldPins Z P) (j : 1+μ ≠ 0) (s : Bits Λ) :
    Tube.product (P ∩ Z.cells) μ (phase s) =
      pinScale Z P μ * ∏ x ∈ Z.read s, (if x ∈ P then pinRate μ else 1) := by
  have v : (P ∩ Z.cells).filter (· ∈ Z.read s) = (Z.read s).filter (· ∈ P) := by
    ext x
    simp only [mem_filter,mem_inter]
    exact ⟨fun k => ⟨k.2,k.1.1⟩,fun k => ⟨⟨k.2,Z.sub s k.1⟩,k.1⟩⟩
  rw [Tube.product,prod_congr rfl (fun _ i => pin_one h j s i),prod_mul_distrib,prod_const,
    ← prod_filter,← prod_filter,v]
  rfl

theorem pin_fields (h : FieldPins Z P) (j : 1+μ ≠ 0) (p : Site d → ℂ) (s : Bits Λ) :
    (∏ x ∈ Z.read s, p x) * Tube.product P μ (phase s) =
      pinScale Z P μ * ((∏ x ∈ Z.read s, pinPrice P μ p x) *
        Tube.product (P \ Z.cells) μ (phase s)) := by
  have e : Tube.product P μ (phase s) =
      Tube.product (P \ Z.cells) μ (phase s) * Tube.product (P ∩ Z.cells) μ (phase s) :=
    by
      have k : P \ Z.cells = P \ (P ∩ Z.cells) := by
        ext x; simp only [mem_sdiff,mem_inter]; tauto
      rw [k,Tube.product,Tube.product,Tube.product,prod_sdiff inter_subset_left]
  rw [e,pin_prod h j]
  simp only [pinPrice,prod_mul_distrib]
  ring

lemma pinRate_bound (i : 0 ≤ γ) (j : γ < 1) :
    Bright (pinRate γ) ∧ ‖pinRate γ‖ ≤ 1 := by
  have e : pinRate γ = (((1-γ)/(1+γ) : ℝ) : ℂ) := by simp [pinRate]
  have g : 0 ≤ (1-γ)/(1+γ) := div_nonneg (sub_nonneg.mpr j.le) (by positivity)
  rw [e,Complex.norm_of_nonneg g]
  exact ⟨Bright.real g,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma pinPrice_le (i : 0 ≤ γ) (j : γ < 1) : ‖pinPrice P γ p x‖ ≤ ‖p x‖ := by
  rw [pinPrice,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  split
  · exact (pinRate_bound i j).2
  simp

lemma pinPrice_bright (i : 0 ≤ γ) (j : γ < 1) (a : Bright (p x)) :
    Bright (pinPrice P γ p x) := by
  apply a.mul
  split
  · exact (pinRate_bound i j).1
  exact Bright.one

end Gibbs.Open3
