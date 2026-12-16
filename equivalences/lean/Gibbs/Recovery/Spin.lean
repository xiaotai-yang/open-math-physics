import Gibbs.Recovery.Pulses

/-!
# Pauli terms between two unrestricted end Hamiltonians

Only the small terms through the separating layer enter the network.
Operators on the first and last systems may have arbitrary spectra.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

def Normalizes (U : Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ) : Prop :=
  ∃ V ∈ unitary (Op ι), ∀ X, U * e X * Uᴴ = e (V*X*Vᴴ)

/-- Data for product Pauli terms. The smaller algebra maps into the
buffered algebra by j and the latter into the full system by f. -/
structure Spin (τ : Type*) [DecidableEq τ]
    (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ) where
  Q : τ → Op μ
  unit : ∀ i, Q i ∈ unitary (Op μ)
  herm : ∀ i, (Q i).IsHermitian
  normA : ∀ i, Normalizes (Q i) (f.comp j)
  normB : ∀ i, Normalizes (Q i) f
  cost : τ → ℝ
  pos : ∀ i, 0 ≤ cost i
  near : Finset τ
  far : Finset τ
  avoids : ∀ i ∉ near, ∀ X, Commute (Q i) (f (j X))
  contained : ∀ i ∉ far, ∃ Y : Op κ, Y.IsHermitian ∧ Q i = f Y
  flips : τ → Finset τ
  sign : ∀ i l, Q i * Q l * (Q i)ᴴ = if l ∈ flips i then -Q l else Q l

def innerMoves (α : Type*) [Fintype α] (e : Op ι →⋆ₐ[ℂ] Op μ) : Set (Endo (Col μ α)) :=
  {L | ∃ H : Op ι, H.IsHermitian ∧ L = motion α (e H)}

def outerMoves (α : Type*) [Fintype α] (f : Op κ →⋆ₐ[ℂ] Op μ) : Set (Endo (Col μ α)) :=
  {L | ∃ H : Op μ, H.IsHermitian ∧ (∀ Y, Commute H (f Y)) ∧ L = motion α H}

lemma turn_trivial {U V : Op μ} (u : U ∈ unitary (Op μ)) (c : Commute U V) :
    U*V*Uᴴ=V := by
  rw [c.eq,Matrix.mul_assoc,show U * Uᴴ = 1 from u.2,mul_one]

omit [Fintype μ] [DecidableEq μ] [DecidableEq τ] in
lemma sum_hermitian {Q : τ → Op μ} (h : ∀ i, (Q i).IsHermitian) (a : τ → ℝ) :
    (∑ i, (a i:ℂ) • Q i).IsHermitian := by
  rw [Matrix.IsHermitian,conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [conjTranspose_smul,(h i).eq,Complex.star_def, Complex.conj_ofReal]

namespace Spin

variable {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} (n : Spin τ j f)

def net (α : Type*) [Fintype α] : Network (Col μ α) τ where
  left := innerMoves α (f.comp j)
  right := outerMoves α f
  P := fun i => turn α (n.Q i)
  G := fun i => motion α (n.Q i)
  cost := n.cost
  near := n.near
  far := n.far
  flips := n.flips

lemma mix (α : Type*) [Fintype α] (a : τ → ℝ) :
    (n.net α).mix a = motion α (∑ i, (a i:ℂ) • n.Q i) := (motion_sum _ _ _).symm

omit [Fintype τ] in
lemma rules (α : Type*) [Fintype α] : (n.net α).Rules := by
  refine ⟨n.pos,⟨0, Matrix.isHermitian_zero, fun _ => Commute.zero_left _,
    (motion_zero _).symm⟩,?_,?_,?_⟩
  · intro i l X
    change turn _ _ (turn _ _ X) = turn _ _ (turn _ _ X)
    rw [turn_after (n.unit i),n.sign]
    split <;> simp only [turn_neg]
  · rintro i hi _ ⟨H,h,rfl⟩ X
    change turn _ _ (motion _ (f (j H)) X) = motion _ _ (turn _ _ X)
    rw [turn_motion (n.unit i),turn_trivial (n.unit i) (n.avoids i hi _)]
    rfl
  · intro i l X
    change turn _ _ (motion _ _ X) =
      if l ∈ n.flips i then -(motion _ _ (turn _ _ X)) else motion _ _ (turn _ _ X)
    rw [turn_motion (n.unit i),n.sign]
    split <;> simp only [motion_neg, ContinuousLinearMap.neg_apply]

lemma unitary_moves (α : Type*) [Fintype α] : UnitaryMoves (n.net α).full := by
  constructor
  · rintro _ ⟨_,⟨H,h,rfl⟩,_,⟨K,k,_,rfl⟩,a,_,rfl⟩ t
    rw [n.mix,← motion_add,← motion_add]
    exact motion_unit _ (((embed_hermitian _ h).add k).add (sum_hermitian n.herm a)) _
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,n.unit i,rfl⟩

end Spin
end Recovery
end Gibbs
