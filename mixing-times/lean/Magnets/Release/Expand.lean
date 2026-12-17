import Magnets.Release.Center

/-! # Exact compression identities for a released site -/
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

lemma herm_right (h : P.IsHermitian) (e : p.test i * P = P) : P * p.test i = P := by
  have k := congrArg Matrix.conjTranspose e
  rwa [conjTranspose_mul,h.eq,(p.proj i).herm.eq] at k

lemma release_test (e : p.test i * P = P) : p.test i * release i P = P := by
  have f : p.flip.test i * P = 0 := by rw [p.opposite,Matrix.sub_mul,one_mul,e,sub_self]
  rw [release,Matrix.mul_sub,e,← Matrix.mul_assoc,← Matrix.mul_assoc,p.slide,Matrix.mul_assoc (J i) (p.flip.test i) P,
    f,mul_zero,zero_mul,sub_zero]

lemma release_central (h : P.IsHermitian) (e : p.test i * P = P) :
    CentralAt i (release i P) := by
  have u := release_test e
  have t := congrArg Matrix.conjTranspose u
  rw [conjTranspose_mul,h.eq,(release_herm h i).eq,(p.proj i).herm.eq] at t
  exact central_spin (p:=p) (show Commute (release i P) (p.test i) from t.trans u.symm)
    (release_comm _ _)

lemma recover (p : Compass) (h : Commute A (J i)) : release i (p.test i*A) = A := by
  have e : J i * p.test i = p.flip.test i * J i := by
    rw [p.opposite,Matrix.sub_mul,one_mul,p.slide,p.opposite,Matrix.mul_sub,mul_one];abel
  rw [release,Matrix.mul_assoc,Matrix.mul_assoc (p.test i),h.eq]
  rw [← Matrix.mul_assoc (p.test i),← Matrix.mul_assoc (J i) (p.test i * J i),
    ← Matrix.mul_assoc (J i) (p.test i),e,Matrix.mul_assoc (p.flip.test i),jj,
    Matrix.mul_neg,mul_one,Matrix.neg_mul,p.opposite,Matrix.sub_mul,one_mul]
  abel

lemma release_sandwich (h : P.IsHermitian) (e : p.test i * P = P)
    (u : Commute G (J i)) (v : Commute (p.test i) G) :
    release i P * G * release i P = release i (P*G*P) := by
  have t := release_comm i P
  have k : p.test i * (release i P * G * release i P) = P*G*P := by
    calc
      _ = P*G*release i P := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,release_test e]
      _ = (P*p.test i)*G*release i P := by rw [herm_right h e]
      _ = _ := by rw [Matrix.mul_assoc P,v.eq,Matrix.mul_assoc,Matrix.mul_assoc,release_test e,
                       Matrix.mul_assoc]
  exact ((recover p ((t.mul_left u).mul_left t)).symm).trans (congrArg (release i) k)

lemma release_proj (h : Projection P) (e : p.test i * P = P) : Projection (release i P) := by
  have y := release_sandwich h.herm e (Commute.one_left _) (Commute.one_right _)
  rw [mul_one,mul_one,h.sq] at y
  exact ⟨release_herm h.herm _,y⟩

lemma release_accept (a : P.IsHermitian) (e : p.test i * P = P) (h : P*ρ.mat = ρ.mat) :
    release i P * ρ.mat = ρ.mat := by
  have u : p.test i * ρ.mat = ρ.mat := by rw [← h,← Matrix.mul_assoc,e]
  have k := congrArg Matrix.conjTranspose (release_test e)
  rw [conjTranspose_mul,(release_herm a _).eq,(p.proj i).herm.eq,a.eq] at k
  exact (show release i P * ρ.mat = release i P * (p.test i*ρ.mat) by rw [u]).trans
    (by rw [← Matrix.mul_assoc,k,h])

end Magnets.Lee
