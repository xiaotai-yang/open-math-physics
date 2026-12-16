import Gibbs.Polymer.Reindex

/-! # Weak correlations for separated insertions on sites -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

variable {w : Finset α → ℝ} {a b e : Finset α → ℂ}

structure Record (loc : α → Site d) (R L : ℕ) (S : Finset α) (X Y : Region d)
    (w : Finset α → ℝ) (a b e : Finset α → ℂ) : Prop where
  positive : Dilute.Positive S w
  splits : Splits loc R L S w
  first : Dom S a w
  second : Dom S b w
  joint : Dom S e w
  cut : ∀ A ⊆ S, ∀ B ⊆ S, Separated loc R L A B → Avoids loc R L B X → Avoids loc R L A Y →
    e (A ∪ B) = a A * b B ∧ a (A ∪ B) = a A * cx w B ∧ b (A ∪ B) = cx w A * b B

lemma Record.pack (g : Record loc R L S X Y w a b e) (l : R ≤ L) :
    let G := grid loc R
    Tests (link loc L) (chunks G S) (hits loc L X) (hits loc L Y)
      (gas G w) (gas G a) (gas G b) (gas G e) := by
  refine ⟨gas_positive g.positive _,g.splits.gas l,gas_dom g.first _,
    gas_dom g.second _,gas_dom g.joint _,?_⟩
  intro P i Q j u r t
  have v (m : Packed (grid loc R) P) (n : Packed (grid loc R) Q)
      (s : Separated loc R L (flat P) (flat Q)) :=
    g.cut _ (flat_sub i) _ (flat_sub j) s
      (by rwa [Avoids,n.parts_flat j]) (by rwa [Avoids,m.parts_flat i])
  rw [← gas_cx]
  exact ⟨cut_gas l i j u (fun m n s => (v m n s).1),
    cut_gas l i j u (fun m n s => (v m n s).2.1),
    cut_gas l i j u (fun m n s => (v m n s).2.2)⟩

theorem Record.bound (g : Record loc R L S X Y w a b e) (l : R ≤ L)
    (c : Scale d R L) (h : Sparse loc S) {r : ℕ} (u : Apart r X Y) (k : Bound S c.q w) :
    ‖Z e S * ((Z w S : ℝ) : ℂ) - Z a S * Z b S‖ ≤
      2 * X.card * exp (-spanRate R L * r) * (Z w S * Z w S) := by
  simpa only [Z_gas] using c.correlation h u (g.pack l) (k.gas c.pos.le _)

theorem Record.normalized (g : Record loc R L S X Y w a b e) (l : R ≤ L)
    (c : Scale d R L) (h : Sparse loc S) {r : ℕ} (u : Apart r X Y) (k : Bound S c.q w)
    (p : 0 < Z w S) {A B E : ℂ} (f : Z a S = A * ((Z w S : ℝ) : ℂ))
    (v : Z b S = B * ((Z w S : ℝ) : ℂ)) (j : Z e S = E * ((Z w S : ℝ) : ℂ)) :
    ‖E - A * B‖ ≤ 2 * X.card * exp (-spanRate R L * r) := by
  have z := g.bound l c h u k
  rw [j,f,v, show ∀ z : ℂ, E*z*z - A*z*(B*z) = (E-A*B)*(z*z) from fun z => by ring,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at z
  exact le_of_mul_le_mul_right z (mul_pos p p)


end Gibbs.Polymer
