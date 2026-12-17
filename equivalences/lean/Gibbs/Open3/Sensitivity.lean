import Gibbs.Open3.Crossing
import Gibbs.Polymer.Observations

/-!
# Sensitivity to changing the background outside the observation window

The two laws need not be pointwise comparable. Each law dominates its own
observable, and the factors on the near side agree.
-/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U V : Finset α}
  {X Y : α → Prop} {w v : Finset α → ℝ}
  {a b c d l r i j : Finset α → ℂ} {z p m : α → ℝ}

lemma Crossing.correlation {t : ℝ} (h : Crossing G S X Y a b c d l r i j)
    (A : Dom S a w) (B : Dom S b v) (C : Dom S c v) (D : Dom S d w)
    (f : Factors G S w) (g : Factors G S v)
    (k : Dilute.Positive S w) (u : Dilute.Positive S v)
    (e : Budget G S p m) (s : Span G S m X Y t)
    (y : Major S w z) (o : Major S v z) (n : ∀ x ∈ S, 0 ≤ z x)
    (q : ∀ x ∈ S, z x ≤ 1) (j' : ∀ x ∈ S, 3*z x*Real.exp (2*m x) ≤ p x) :
    ‖Z a S * Z b S - Z c S * Z d S‖ ≤
      2 * (Real.exp (-t) * (∑ x ∈ S with X x, p x)) * (Z w S * Z v S) := by
  have z := e.connection s (f.fuse g) (fuse_pos k u) (fuse_major k u y o q)
    (fun _ l => mul_nonneg (by norm_num) (n _ l)) j'
  rw [Z_fuse] at z
  rw [mul_assoc (2:ℝ)]
  exact (h.compare A B C D).trans (mul_le_mul_of_nonneg_left z (by norm_num))

end Gibbs.Open3
end

noncomputable section
open Finset Real Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d}
  {S : Finset α} {X Y : Region d}
  {w v : Finset α → ℝ} {a b : Finset α → ℂ}

structure Change (loc : α → Site d) (R L : ℕ) (S : Finset α) (X Y : Region d)
    (w v : Finset α → ℝ) (a b : Finset α → ℂ) : Prop where
  positive : Dilute.Positive S w
  positive' : Dilute.Positive S v
  factors : Splits loc R L S w
  factors' : Splits loc R L S v
  first : Dom S a w
  second : Dom S b v
  cut : ∀ U ⊆ S, ∀ V ⊆ S, Separated loc R L U V → Avoids loc R L V X → Avoids loc R L U Y →
    a (U ∪ V) = a U * cx w V ∧ b (U ∪ V) = a U * cx v V ∧ w U = v U

lemma Change.pack (h : Change loc R L S X Y w v a b) (l : R ≤ L) :
    let G := grid loc R
    Crossing (link loc L) (chunks G S) (hits loc L X) (hits loc L Y)
      (gas G a) (gas G (cx v)) (gas G b) (gas G (cx w))
      (gas G a) (gas G (cx w)) (gas G (cx v)) (gas G (cx v)) := by
  dsimp only
  intro P i Q j u r t
  have k (m : Packed (grid loc R) P) (n : Packed (grid loc R) Q)
      (s : Separated loc R L (flat P) (flat Q)) :=
    h.cut _ (flat_sub i) _ (flat_sub j) s
      (by rwa [Avoids,n.parts_flat j]) (by rwa [Avoids,m.parts_flat i])
  refine ⟨cut_gas l i j u (fun m n s => (k m n s).1),cut_gas l i j u ?_,
    cut_gas l i j u (fun m n s => (k m n s).2.1),cut_gas l i j u ?_⟩
  · intro m n s
    rw [cx,h.factors' _ (flat_sub i) _ (flat_sub j) s,Complex.ofReal_mul]
    rfl
  intro m n s
  rw [cx,h.factors _ (flat_sub i) _ (flat_sub j) s,(k m n s).2.2,Complex.ofReal_mul]
  rfl

theorem Change.bound (h : Change loc R L S X Y w v a b) (l : R ≤ L) (c : Scale d R L)
    (u : Sparse loc S) {r : ℕ} (g : Apart r X Y)
    (k : Bound S c.q w) (m : Bound S c.q v) :
    ‖Z a S * ((Z v S : ℝ) : ℂ) - Z b S * ((Z w S : ℝ) : ℂ)‖ ≤
      2 * X.card * exp (-spanRate R L * r) * (Z w S * Z v S) := by
  have y := (h.pack l).correlation (gas_dom h.first _) (gas_dom h.positive'.cx_dom _)
    (gas_dom h.second _) (gas_dom h.positive.cx_dom _) (h.factors.gas l) (h.factors'.gas l)
    (gas_positive h.positive _) (gas_positive h.positive' _) (c.edges u) (span g)
    (k.gas c.pos.le _) (m.gas c.pos.le _) (fun _ _ => pow_nonneg c.pos.le _)
    (fun _ _ => pow_le_one₀ c.pos.le c.small) (fun _ i => c.price_le (mem_chunks.mp i).2.1)
  simp only [Z_gas,Z_cx] at y
  apply y.trans
  rw [neg_mul,mul_assoc (2:ℝ) (X.card : ℝ),mul_comm (X.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c.incident u X) (exp_pos _).le) (by norm_num))
    (mul_nonneg (h.positive.total (Subset.refl _)) (h.positive'.total (Subset.refl _)))

theorem Change.normalized (h : Change loc R L S X Y w v a b) (l : R ≤ L)
    (c : Scale d R L) (u : Sparse loc S) {r : ℕ} (g : Apart r X Y)
    (k : Bound S c.q w) (m : Bound S c.q v)
    (p : 0 < Z w S) (q : 0 < Z v S) {A B : ℂ} (e : Z a S = A * ((Z w S : ℝ) : ℂ))
    (f : Z b S = B * ((Z v S : ℝ) : ℂ)) :
    ‖A - B‖ ≤ 2 * X.card * exp (-spanRate R L * r) := by
  have y := h.bound l c u g k m
  rw [e,f,show ∀ z z' : ℂ, A*z*z' - B*z'*z = (A-B)*(z*z') from fun z z' => by ring,
    norm_mul,norm_mul,Complex.norm_of_nonneg p.le,Complex.norm_of_nonneg q.le] at y
  exact le_of_mul_le_mul_right y (mul_pos p q)

end Gibbs.Open3
