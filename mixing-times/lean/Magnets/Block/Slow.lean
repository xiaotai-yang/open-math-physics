import Magnets.Block.Window
import Magnets.Filter.Parity

/-! # A basis-independent bottleneck for the physical sampler -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

open AxisOrder
variable [Nonempty Λ] {m : ℕ} {Δ : Interaction d}


variable {S : Sample d} {U₀ : Gate S.Space} {F₀ : Family d} {t a' : ℝ}

theorem tested [Nonempty S.sites] (g : Expands U₀ M)
    (l : Q ⊆ S.sites) (i : I ⊆ S.sites) (k : Supported I (voteTest U₀ Q))
    (r : RangeOn S.sites S.D m) (w : Incident S.sites S.D J₀)
    (y : 4*(M*(2*m+1)^d) ≤ Q.card)
    (o : 2*(J₀*I.card) ≤ exp (3*t)) (b : 2 ≤ exp (3*t))
    (v : centralMass (frame U₀ S.energy) Q ≤ exp (-(2*a'+6)*t)) :
    Barrier.Tests S (voteTest U₀ Q) (exp (-a'*t)) := by
  have p : Barrier.size (frame U₀ S.energy) (window S.sites Q) ≤ exp (-(a'+3)*t) := by
    apply le_of_sq_le_sq _ (exp_nonneg _)
    rw [window_size,sq,←exp_add]
    exact v.trans_eq (by ring_nf)
  have e : exp (3*t) * exp (-(a'+3)*t) = exp (-a'*t) := by rw [←exp_add];ring_nf
  have u : 4*M ≤ Q.card := by
    apply le_trans _ y
    apply Nat.mul_le_mul_left
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨(window_size_ham g l i k S.energy_mat r w y).trans
      ((mul_le_mul o p (Barrier.size_nn _ _) (exp_nonneg _)).trans_eq e),
    fun x j => (window_size_seed g l u S.energy x j).trans
      ((mul_le_mul b p (Barrier.size_nn _ _) (exp_nonneg _)).trans_eq e)⟩

theorem slow (w : Bounds F₀ m J₀) :
    ∃ a t₀ : ℝ, 0 < a ∧ 1 ≤ t₀ ∧ ∀ S ∈ F₀, ∀ [Nonempty S.sites],
    ∀ {I Q : Region d}, I.Nonempty → I ⊆ S.sites → Q ⊆ I →
    ∀ {U₀ : Gate S.Space} {M : ℕ}, Preserves U₀ I → Expands U₀ M →
    4*(M*(2*m+1)^d) ≤ Q.card → EvenLaw (frame U₀ S.energy).gibbs →
    ∀ t ≥ t₀, (I.card:ℝ) ≤ exp t →
    centralMass (frame U₀ S.energy) Q ≤ exp (-a*t) → Lower S (exp t) := by
  obtain ⟨a,t₀,y,p,h⟩ := Barrier.slow w
  refine ⟨2*a+6,max t₀ J₀,by positivity,p.trans (le_max_left _ _),?_⟩
  intro S s ns I Q k i l U₀ M f u m' r t e g v
  obtain ⟨z,c⟩ := max_le_iff.mp e
  have n := p.trans z
  have b : Supported I (voteTest U₀ Q) := f ((majority_supported (l.trans i)).weaken l)
  have j : centralMass (frame U₀ S.energy) Q ≤ 1/2 := by
    apply v.trans
    rw [neg_mul,exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [add_one_le_exp ((2*a+6)*t),mul_pos y (zero_lt_one.trans_le n)]
  have o : S.target.mean (voteTest U₀ Q) = 0 := by
    rw [Sample.target,←frame_mean U₀,voteTest,turn_undo]
    exact r.majority _
  have x : 1/2 ≤ (S.target.mean ((voteTest U₀ Q)ᴴ * voteTest U₀ Q)).re := by
    rw [Sample.target,←frame_mean U₀,map_mul,turn_star,voteTest,turn_undo]
    exact le_trans (by linarith only [j]) (majority_spread _ _)
  obtain ⟨d₁,d₂⟩ := budget_exp w.nonneg c n g
  exact h S s k i _ b (voteTest_norm _ _) o x t z g
    (tested u (l.trans i) i b (w.range S s) (w.incident S s) m' d₁ d₂ v)

end Chiral
end Magnets
