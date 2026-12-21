import JointAreaLaws.Cells.Touch

/-! End-to-end conversion of a finite virtual network to one
nearest-neighbor Hamiltonian. -/
noncomputable section
namespace JointAreaLaws.Cells.Paths
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 900000

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {D d k : ℕ} {Λ : Box D d} (e : X ≃ Λ.Config)
  (L : Network I X) (Q : Paths Λ L.n k)
  {t ε a g u B : ℝ} {p : I → ℝ} {f : Λ.Point → ℝ}

def fee (k : ℕ) (ε a g u : ℝ) :=
  24*ε*a + 48*ε^2*(a + 2*k*g) + u

theorem spent (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (h₁ : ∀ i,f (Q.head i)+f (Q.tail i) ≤ a*p i)
    (h₂ : ∀ i,t*|L.w i| ≤ a*p i)
    (h₃ : ∀ i,L.amplitude t i ≤ g*p i)
    (h₄ : ∀ i,pathTax (L.n i) ε t ≤ u*p i) :
    ∑ i,L.estimate ε t (expense L Q t f) i ≤ fee k ε a g u * ∑ i,p i := by
  have hs := total_expense L Q ht f
  have he := (sum_le_sum (s := univ) (fun i _ => h₁ i)).trans_eq (Finset.mul_sum _ _ _).symm
  have ha := (sum_le_sum (s := univ) (fun i _ => h₃ i)).trans_eq (Finset.mul_sum _ _ _).symm
  have hb := hs.trans (add_le_add he (mul_le_mul_of_nonneg_left ha (by positivity)))
  have hw := (sum_le_sum (s := univ) (fun i _ => h₂ i)).trans_eq (Finset.mul_sum _ _ _).symm
  have hz := (sum_le_sum (s := univ) (fun i _ => h₄ i)).trans_eq (Finset.mul_sum _ _ _).symm
  rw [← Finset.mul_sum] at hw
  simp only [Network.estimate,charge,sum_add_distrib,← Finset.mul_sum,fee]
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 48*ε^2),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 24*ε)]

variable [Nonempty X]

theorem realize (K : Energy X) (hK : K.mat = L.virtual t) (ht : 0 ≤ t)
    (hε : 0 ≤ ε) (he : ε ≤ 1/4) (hu : ∀ i,Line.error (L.n i) (L.w i) ≤ ε)
    (h : aligned e L Q) (hb : Supply e L.base f)
    (h₀ : ∀ z,f z + 6*k*t ≤ B)
    (h₁ : ∀ i,f (Q.head i)+f (Q.tail i) ≤ a*p i)
    (h₂ : ∀ i,t*|L.w i| ≤ a*p i)
    (h₃ : ∀ i,L.amplitude t i ≤ g*p i)
    (h₄ : ∀ i,pathTax (L.n i) ε t ≤ u*p i) :
    ∃ (ρ : State (X × Bundle L.n)) (H : Q.site.Local 1 B),
      H.σ = ρ.relabel (Q.pack e).symm ∧ ρ.Faithful ∧
        (left ρ).entropy K.gibbs + S (right ρ) ≤ fee k ε a g u * ∑ i,p i := by
  obtain ⟨E,hE,hd⟩ := L.incremental (expense L Q t f) ht he hu hK
    (fun s i _ => exposure e L Q ht h hb s i) univ
  obtain ⟨H,hH⟩ := (physical e L Q ht h (fun i => (hu i).trans he) hb).realize hE h₀
  refine ⟨E.gibbs,H,hH,E.faithful,?_⟩
  have hh := hd E.gibbs
  rw [State.entropy_self,zero_add] at hh
  exact hh.trans (spent L Q ht hε h₁ h₂ h₃ h₄)

end JointAreaLaws.Cells.Paths
