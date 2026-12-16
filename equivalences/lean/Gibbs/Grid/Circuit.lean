import Gibbs.Grid.Error

/-! # Composition across colors with a uniform error for every input -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Grid
variable {d z M R r s a k : ℕ} {Λ I S Q T U P A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {p q : Site d} {ρ σ : State (Block H)}

def budget (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, M => budget d k (M+12) + count d M

inductive Circuit (H : Sample d) (z : ℕ) : ℕ → Process H → Prop where
  | start : Circuit H z 0 id
  | step {r n : ℕ} {X P : Region d} {ε : ℝ} {f g : Process H}
      (b : Circuit H z n f) (j : Separate H.sites z P) (l : Layer H z r X ε P g) :
      Circuit H z (n+1) (g ∘ f)

lemma empty_region (ρ : State (Block H)) : LocalError H ρ ∅ s 0 := by
  intro Y y v _
  obtain rfl := subset_empty.mp v
  apply tensor_states
  intro A B
  obtain ⟨a,rfl⟩ := (Supported.full A).scalar
  obtain ⟨b,rfl⟩ := (Supported.full B).scalar
  rw [smul_kronecker,kronecker_smul,one_kronecker_one,State.mean_smul,State.mean_smul,
    State.mean_smul,State.mean_smul,State.mean_one,State.mean_one]

lemma prepare_front (u : Patches F a s ε) (v : H ∈ F) (e : 0 ≤ ε)
    (h : 0 < z) (l : 4^d * (40*s) ≤ z) (j : 6*z ≤ a*s) (C : Finset (Color d)) :
    ∃ f, Circuit H z C.card f ∧ ∀ (ρ : State (Block H)) (M : ℕ),
      LocalError H (f ρ) (front H.sites z (40*s) C) (M*z) (budget d C.card M * ε) := by
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨_,.start,fun ρ M => ?_⟩
    rw [front_start,card_empty,budget,Nat.cast_zero,zero_mul]
    exact empty_region _
  | @insert c C i ih =>
    obtain ⟨f,b,k⟩ := ih
    have m := le_trans (Nat.le_mul_of_pos_left (40*s) (by positivity : 0 < 4^d)) l
    obtain ⟨g,w⟩ := exists_layer u v m j (front H.sites z (40*s) C) (group H.sites z c)
    rw [card_insert_of_notMem i]
    refine ⟨_,.step b (group_sep h c) w,fun ρ M => ?_⟩
    rw [budget,Nat.cast_add,add_mul]
    exact w.bound e (group_sep h c) h (front_next h l i) (k ρ _)

theorem prepare (u : Patches F a s ε) (v : H ∈ F) (e : 0 ≤ ε)
    (h : 0 < z) (l : 4^d * (40*s) ≤ z) (j : 6*z ≤ a*s) :
    ∃ f, Circuit H z (4^d) f ∧ ∀ (ρ : State (Block H)) (M : ℕ),
      LocalError H (f ρ) H.sites (M*z) (budget d (4^d) M * ε) := by
  have w := prepare_front u v e h l j univ
  simp only [front_end,card_univ,colors] at w
  exact w

end Grid
end Gibbs
