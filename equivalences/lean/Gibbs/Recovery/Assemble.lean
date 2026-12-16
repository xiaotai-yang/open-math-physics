import Gibbs.Recovery.Far

/-! # From overlapping supports to the signs and speed of the Pauli dynamics -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}
namespace Expansion
variable (p : Expansion Λ H S R)

def changes (i : Label S) : Finset (Label S) := by
  classical
  exact univ.filter fun l : Label S => ¬Commute (p.P i) (p.P l)

lemma mem_changes {i l : Label S} : l ∈ p.changes i ↔ ¬Commute (p.P i) (p.P l) := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma changes_overlap (i l : Label S) (m : l ∈ p.changes i) :
    ¬Disjoint (backing i) (backing l) := fun e =>
  p.mem_changes.mp m (disjoint_supported (p.contained i) (p.good i).supp (p.good l).supp e)

lemma changed (i l : Label S) : p.P i * p.P l * (p.P i)ᴴ =
    if l ∈ p.changes i then -p.P l else p.P l := by
  have u := (p.good i).word.unitary
  split
  · rename_i t
    have v := ((p.good i).word.signed (p.good l).word).resolve_left (p.mem_changes.mp t)
    rw [v,neg_mul,Matrix.mul_assoc,show p.P i * (p.P i)ᴴ = 1 from u.2,mul_one]
  · rename_i t
    exact turn_trivial u (not_not.mp (mt p.mem_changes.mpr t))

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} (a : Frame u g (f.comp j)) (b : Frame z g f)

def toSpin : Spin (Label S) j f where
  Q := fun i => g (p.P i)
  unit := fun i => map_unitary g (p.good i).word.unitary
  herm := fun i => embed_hermitian g (p.good i).herm
  normA := fun i => a.normal (p.good i).word
  normB := fun i => b.normal (p.good i).word
  cost := toll H
  pos := fun _ => norm_nonneg _
  near := source I S
  far := exitSet Q S
  avoids := fun i t => a.out (p.contained i) (p.good i).supp (not_not.mp (mt mem_source.mpr t))
  contained := fun i t => b.in_hermitian
    ((p.good i).supp.weaken (not_not.mp (mt mem_exit.mpr t))) (p.good i).herm
  flips := p.changes
  sign := by
    intro i l
    rw [← embed_star, ← map_mul, ← map_mul,p.changed]
    split <;> simp

lemma speed (h : I.Nonempty) (y : 0 ≤ J) (t : Incident Λ H J) :
    ((p.toSpin a b).net ι).SpeedAt (p.weight h) (velocity d R J) :=
  ⟨(velocity_pos _ _ y).le,p.weight_pos h,fun _ m => p.weight_source h m,
    fun i _ => p.weighted_neighbors h y t (p.changes_overlap i)⟩

lemma represents {A : Op ι} {C D : Op μ}
    (e : A.IsHermitian) (k : C.IsHermitian) (o : ∀ Y, Commute C (f Y))
    (v : D = f (j A) + C + g (∑ X ∈ S, term Λ H X)) :
    (p.toSpin a b).Represents D := by
  refine ⟨A,e,C,k,o,p.a,p.bounded,?_⟩
  rw [v,p.value,map_sum]
  simp only [map_smul,toSpin]

end Expansion
end Gibbs.Recovery
