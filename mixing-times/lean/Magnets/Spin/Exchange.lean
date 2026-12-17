import Magnets.Spin.Geometry

/-! # Anisotropic Pauli exchange and a transverse field -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

abbrev Coupling (d : ℕ) := Edge d → Axis → ℝ

def lsite (e : Edge d) : ends e := ⟨e.1,left_in e⟩
def rsite (e : Edge d) : ends e := ⟨e.2,right_in e⟩

/-- On a pair this is XX, YY, or ZZ. -/
def two (e : Edge d) (a : Axis) :=
  onsite (ends e) (lsite e,a) * onsite (ends e) (rsite e,a)

lemma two_herm (e : Edge d) (a : Axis) : (two e a).IsHermitian := by
  rw [IsHermitian,two,conjTranspose_mul,(onsite_hermitian _ _).eq,(onsite_hermitian _ _).eq]
  by_cases h : e.1 = e.2
  · rw [show lsite e = rsite e from Subtype.ext h]
  exact (onsite_commute (x := lsite e) (y := rsite e) h _ _).symm.eq

lemma two_norm (e : Edge d) (a : Axis) : ‖two e a‖ = 1 := by
  rw [two,CStarRing.norm_mem_unitary_mul _ (onsite_unitary (ends e) (lsite e,a)),onsite_norm]

def pairTerm (w : Coupling d) (e : Edge d) :=
  ∑ a : Axis, (w e a:ℂ) • two e a

lemma pair_herm (w : Coupling d) (e : Edge d) : (pairTerm w e).IsHermitian := by
  rw [IsHermitian,pairTerm,conjTranspose_sum]
  simp only [conjTranspose_smul,(two_herm _ _).eq,Complex.star_def,Complex.conj_ofReal]

lemma pair_bound {w : Coupling d} (b : ∀ a, |w e a| ≤ J) :
    ‖pairTerm w e‖ ≤ 3*J := by
  refine (norm_sum_le _ _).trans ?_
  have k (a : Axis) : ‖(w e a:ℂ) • two e a‖ ≤ J := by
    rw [norm_smul,two_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact b a
  exact (sum_le_sum fun a _ => k a).trans_eq (by simp [Axis])

def exchange (E : Finset (Edge d)) (w : Coupling d) :=
  Assembly.make (fun e : E => ends e.val) (fun e => pairTerm w e.val)

lemma exchange_herm (E : Finset (Edge d)) (w : Coupling d) :
    HermitianOn Λ (exchange E w) :=
  Assembly.hermitian (fun e : E => ends e.val) (fun e => pairTerm w e.val)
    (fun e => pair_herm w e.val) Λ

lemma exchange_range (q : Short R E) (w : Coupling d) :
    RangeOn Λ (exchange E w) R :=
  Assembly.finite_range (fun e : E => ends e.val) (fun e => pairTerm w e.val) q.small Λ

def strength (d R : ℕ) (J : ℝ) := ((((2*R+1)^d)^2:ℕ):ℝ) * (3*J)

lemma exchange_cost {w : Coupling d} (q : Short R E) (p : 0 ≤ J)
    (b : ∀ e ∈ E, ∀ a, |w e a| ≤ J) :
    Incident Λ (exchange E w) (strength d R J) :=
  Assembly.incident (fun e : E => ends e.val) (fun e => pairTerm w e.val) (by positivity : 0 ≤ 3*J)
    (fun e => pair_bound (b _ e.property)) q.degree Λ

def transverse (x : Site d) (h : ℝ) :=
  (h:ℂ) • renameOp (readBit x) (pauli 0)

def field (Λ : Region d) (h : ℝ) :=
  Assembly.make (fun i : Λ => {i.val}) (fun i => transverse i.val h)

lemma field_herm (Λ : Region d) (h : ℝ) : HermitianOn Λ (field Λ h) := by
  apply Assembly.hermitian
  intro x
  rw [IsHermitian,transverse,conjTranspose_smul,← embed_star,(pauli_hermitian _).eq,
    Complex.star_def,Complex.conj_ofReal]

lemma field_range (Λ : Region d) (h : ℝ) (R : ℕ) : RangeOn Λ (field Λ h) R := by
  apply Assembly.finite_range
  intro i y hy z hz
  rw [mem_singleton.mp hy,mem_singleton.mp hz]
  apply near_self

lemma field_cost (Λ : Region d) (h : ℝ) : Incident Λ (field Λ h) |h| := by
  have e : ((1:ℕ):ℝ)*|h| = |h| := by simp
  rw [← e]
  apply Assembly.incident _ _ (abs_nonneg _)
  · intro i
    rw [transverse,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    apply (embed_norm _ _).trans
    have a : pauli 0 ∈ unitary (Op Bool) := by
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose,(pauli_hermitian _).eq]
      exact ⟨pauli_square _,pauli_square _⟩
    exact (CStarRing.norm_of_mem_unitary a).le
  · intro x
    apply card_le_one.mpr
    intro i hi j hj
    exact Subtype.ext ((mem_singleton.mp (mem_filter.mp hi).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hj).2))

end Magnets
