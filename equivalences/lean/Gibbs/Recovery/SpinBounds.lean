import Gibbs.Recovery.SpinPaths

/-!
# The two propagation estimates for a noncommuting Hamiltonian

The endpoint on the smaller algebra is arbitrary. So is the Hamiltonian
commuting with the buffered algebra. The constants involve only the two
cuts, the coefficient costs and the weighted sums over anticommuting pairs.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {τ : Type*} [Fintype τ] [DecidableEq τ]
namespace Spin
variable {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} (n : Spin τ j f)
  {t : ℝ} {X : Col μ α}

def Represents (H : Op μ) : Prop :=
  ∃ A : Op ι, A.IsHermitian ∧ ∃ C : Op μ, C.IsHermitian ∧ (∀ Y, Commute C (f Y)) ∧
    ∃ a : τ → ℝ, (∀ i, |a i| ≤ n.cost i) ∧
      H = f (j A) + C + ∑ i, (a i:ℂ) • n.Q i

variable {n} {H : Op μ} {D : Energy μ}

lemma Represents.neg (r : n.Represents H) : n.Represents (-H) := by
  obtain ⟨A,h,C,k,c,a,p,rfl⟩ := r
  refine ⟨-A,h.neg,-C,k.neg,fun Y => (c Y).neg_left,fun i => -a i,
    fun i => by simpa using p i,?_⟩
  simp only [map_neg,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  abel

lemma Represents.step (r : n.Represents H) (α : Type*) [Fintype α] :
    motion α H ∈ (n.net α).full.step := by
  obtain ⟨A,h,C,k,c,a,p,rfl⟩ := r
  refine ⟨_,⟨A,h,rfl⟩,_,⟨C,k,c,rfl⟩,a,p,?_⟩
  rw [n.mix,motion_add,motion_add]
  rfl

lemma Represents.orbit (r : n.Represents D.mat) (h : X ∈ Inside α (f.comp j)) (t : ℝ) :
    Path (n.net α).full (Inside α (f.comp j)) |t| (turn α (D.rotor t) X) := by
  rw [← evolution_turn]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    simpa only [zero_add] using (Path.start h).step (r.step _) ht
  · have e : evolution (motion α D.mat) t = evolution (motion α (-D.mat)) (-t) := by
      rw [motion_neg,evolution,evolution, Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]
    rw [e,abs_of_neg (lt_of_not_ge ht)]
    simpa only [zero_add] using (Path.start h).step (r.neg.step _)
      (neg_nonneg.mpr (le_of_not_ge ht))

variable [Nonempty μ] [Nonempty κ]

theorem Represents.long (r : n.Represents D.mat) (h : X ∈ Inside α (f.comp j))
    (t : ℝ) (φ) (p : φ ∈ Tests α f) :
    ‖φ (turn α (D.rotor t) X)‖ ≤ 2 * Real.exp (2*(n.net α).startCost * |t|) :=
  ((n.data α).cost (n.rules α)).long (n.control α) (r.orbit h t) p

theorem Represents.short (r : n.Represents D.mat) (h : X ∈ Inside α (f.comp j))
    {w : τ → ℝ} {v s : ℝ} (q : (n.net α).SpeedAt w v)
    (small : 8*(n.net α).endCost w * Real.exp (v*s)*s ≤ 1) (ht : |t| ≤ s) :
    (∀ φ ∈ Tests α f, ‖φ (turn α (D.rotor t) X)‖ ≤ 2) ∧
    ∃ Y ∈ Inside α f, ∀ φ ∈ Tests α f, ‖φ (Y-turn α (D.rotor t) X)‖ ≤
      8*(n.net α).endCost w * Real.exp (v*s)*|t| := by
  obtain ⟨a,Y,p,b⟩ := ((n.data α).separates (n.rules α) q).short
    (n.control α) small (r.orbit h t) ht
  exact ⟨a,Y,n.cut_result p,b⟩

end Spin
end Recovery
end Gibbs
