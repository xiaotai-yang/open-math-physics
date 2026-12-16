import Gibbs.Recovery.Sides

/-! # Applying the maximum principle to two density matrices -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {ρ : State μ} {σ : State κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {L : Energy κ}
  {V : Op (κ × α)} {X Y : Col μ α}
variable [DecidableEq α]

lemma norm_eq_re_of_real {z : ℂ} (h : star z = z) : ‖z‖ = |z.re| := by
  have e : (z.re:ℂ) = z := Complex.ext rfl (Complex.conj_eq_iff_im.mp h).symm
  calc
    ‖z‖ = ‖(z.re:ℂ)‖ := by rw [e]
    _ = |z.re| := Complex.norm_real _

lemma center_estimate (p : Reduction ρ f σ L) (d : ρ.Faithful)
    (v : V.IsHermitian) (k : ‖V‖ ≤ 1)
    {Z : Col κ α} (z : IsometryCol Z) (x : ∀ i, X i = f (Z i))
    {a s b : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) (hb : 0 ≤ b)
    (near : ∀ t : ℝ, |t| ≤ s →
      ‖readout ρ f L V X (t*Complex.I)‖ ≤ 2 ∧
      |(readout ρ f L V X (t*Complex.I)).im| ≤ b * |t|)
    (far : ∀ t : ℝ, s ≤ |t| →
      ‖readout ρ f L V X (t*Complex.I)‖ ≤ Real.exp (a * |t|)) :
    ‖trace (reduced (ρ.eval Real.sqrt) X * levels α f V) -
      trace (reduced (L.power (1/2)) Z * V)‖ ≤ b+4*price a s := by
  let F := readout ρ f L V X
  have h : (L.power (1/2)).IsHermitian := L.power_star _
  have l : F 0 = trace (reduced (L.power (1/2)) Z * V) := by
    unfold F
    rw [funext x, readout_start p]
  have m : F (1/2) = trace (reduced (ρ.eval Real.sqrt) X * levels α f V) :=
    readout_mid d
  have u : star (F 0) = F 0 := by rw [l,trace_real (reduced_pos _ _).isHermitian v]
  have w : star (F (1/2)) = F (1/2) := by
    rw [m,trace_real (reduced_pos _ _).isHermitian (embed_hermitian _ v)]
  have l₀ : ‖F 0‖ ≤ 1 := by
    rw [l]
    exact (reduced_bound h (by rw [L.power_mul, show (1/2:ℝ)+1/2=1 by norm_num,
      p.log,State.trace_mat]) z _).trans k
  have x₁ : IsometryCol X := by rw [funext x];exact z.embedded f
  have l₁ : ‖F (1/2)‖ ≤ 1 := by
    rw [m]
    exact (reduced_bound (State.log_star d) (by rw [State.log_square d,State.trace_mat])
      x₁ _).trans ((embed_norm _ _).trans k)
  have e : F 1 = F 0 := by
    have q : F (1+(0:ℝ)*Complex.I) = star (F ((0:ℝ)*Complex.I)) := readout_right d v _
    simpa only [Complex.ofReal_zero,zero_mul,add_zero,u] using q
  obtain ⟨M,hM,n⟩ := readout_bounded (ρ := ρ) (f := f) (L := L) (V := V) (X := X)
  rw [← m,← l,norm_eq_re_of_real (by rw [star_sub,w,u])]
  apply strip_damped readout_diff e (Complex.conj_eq_iff_im.mp u) l₀ l₁ hM ha hs hb n
  · rintro y (rfl|rfl) t ht
    · simpa only [Complex.ofReal_zero,zero_add] using near t ht
    · simp only [Complex.ofReal_one,readout_right d v,Complex.star_def,
        Complex.norm_conj,Complex.conj_im,abs_neg]
      exact near t ht
  · rintro y (rfl|rfl) t ht
    · simpa only [Complex.ofReal_zero,zero_add] using far t ht
    · simp only [Complex.ofReal_one,readout_right d v,norm_star]
      exact far t ht

end Recovery
end Gibbs
