import Magnets.Release.Expand

/-!
# Extending a rank-one test over already measured sites

If all bits outside T have been measured then a test supported entirely on
T accepts with certainty and compresses each observable on T to a scalar.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

def Compress (T : Finset ι) (P : Op (Bits Λ)) :=
  ∀ G, Supported T G → ∃ z : ℂ, ‖z‖ ≤ ‖G‖ ∧ P*G*P = z • P

structure Witness (T : Finset ι) (P : Op (Bits Λ)) : Prop extends Projection P where
  support : Supported T P
  compress : Compress T P

def Success (ρ : State (Bits Λ)) (T : Finset ι) (r : ℝ) :=
  ∃ P, Witness T P ∧ 1-prob ρ P ≤ r

lemma Compress.free (k : Compress T P) (h : Projection P) (e : p.test i * P = P)
    (m : i.val ∉ T) : Compress T (release i P) := by
  intro G a
  obtain ⟨z,u,v⟩ := k G a
  refine ⟨z,u,?_⟩
  rw [release_sandwich h.herm e (center_j a m) (p.commutes a m),v]
  simp only [release,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

lemma Branch.compress (b : Branch s ρ) (T : Finset ι) :
    Projection ρ.mat ∧ ρ.mat*ρ.mat = ρ.mat ∧ Compress T ρ.mat := by
  have h := b.pure 1
  rw [mul_one,State.mean_one,one_smul] at h
  exact ⟨⟨ρ.psd.isHermitian,h⟩,h,fun G _ => ⟨_,ρ.mean_bound _,b.pure G⟩⟩

lemma Branch.expand (b : Branch s ρ) (h : Frozen ρ (Λ \ T)) (i : S ⊆ Λ \ T) :
    ∃ P, Projection P ∧ P*ρ.mat = ρ.mat ∧ Compress T P ∧ Central S P ∧
      ∀ j : Λ, j.val ∈ Λ \ T → j.val ∉ S → ∃ p : Compass, p.test j * P = P := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨p,r,t⟩ := b.compress T
    exact ⟨_,p,r,t,fun _ k => (notMem_empty _ k).elim,fun j u _ => h j u⟩
  | @insert x S e ih =>
    have l := i (mem_insert_self x S)
    let k : Λ := ⟨x,(mem_sdiff.mp l).1⟩
    obtain ⟨P,v,u,w,y,f⟩ := ih ((subset_insert _ _).trans i)
    obtain ⟨p,g⟩ := f k l e
    refine ⟨release k P,release_proj v g,release_accept v.herm g u,
      w.free v g (mem_sdiff.mp l).2,?_,?_⟩
    · intro j m
      rcases mem_insert.mp m with m|m
      · rw [show j=k from Subtype.ext m];exact release_central v.herm g
      have r : k.val ≠ j.val := fun z => e (show k.val ∈ S from z.symm ▸ m)
      have a := (supp_j (at_self k)).off j (by simpa using Ne.symm r)
      exact ⟨(release_other (y j m).1.symm a.1.symm).symm,
        (release_other (y j m).2.symm a.2.symm).symm⟩
    intro j m z
    obtain ⟨q,c⟩ := f j m (fun g => z (mem_insert_of_mem g))
    have n : j.val ≠ k.val := fun t => z (mem_insert.mpr (Or.inl t))
    have d := q.commutes (supp_j (at_self k)) (by simpa using n)
    exact ⟨q,by rw [release,Matrix.mul_sub,c,← Matrix.mul_assoc,← Matrix.mul_assoc,d.eq,
      Matrix.mul_assoc _ _ P,c]⟩

theorem Branch.success (b : Branch s ρ) (h : Frozen ρ (Λ \ T)) : Success ρ T 0 := by
  obtain ⟨P,v,u,w,y,_⟩ := b.expand h (Subset.refl _)
  refine ⟨P,⟨v,y,w⟩,?_⟩
  rw [prob,State.mean,trace_mul_comm,u,State.trace_mat,Complex.one_re,sub_self]

end Magnets.Lee
