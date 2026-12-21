import JointAreaLaws.Paper

/-!
Physical variables for applications. Any witness at dimensionless
strength βJ can be realized by a Hamiltonian of strength at most J
at the prescribed inverse temperature β.
-/
noncomputable section
namespace JointAreaLaws
open Real Gibbs Matrix Bits
open scoped Matrix.Norms.L2Operator

namespace Box
variable {D d R : ℕ} {β J b : ℝ} {Λ : Box D d}

theorem mi_congr {ρ σ : State Λ.Config} (h : ρ.mat = σ.mat) (A : Λ.Region) :
    Λ.mi ρ A = Λ.mi σ A := by
  have he : (Λ.onCut A ρ).mat = (Λ.onCut A σ).mat := by
    rw [onCut,onCut,State.relabel_mat,State.relabel_mat,h]
  rw [mi,mi,mutualInfo,mutualInfo,S_congr he,
    S_congr (show (left (Λ.onCut A ρ)).mat = (left (Λ.onCut A σ)).mat by
      rw [left_mat,left_mat,he]),
    S_congr (show (right (Λ.onCut A ρ)).mat = (right (Λ.onCut A σ)).mat by
      rw [right_mat,right_mat,he])]

def Local.withBound (H : Λ.Local R b) (h : b ≤ J) : Λ.Local R J :=
  ⟨H.E,H.term,H.total,H.hermitian,H.support,H.range,fun x => (H.strength x).trans h⟩

theorem Local.physical (H : Λ.Local R (β*J)) (hβ : 0 < β) :
    ∃ G : Λ.Local R J,(G.atBeta hβ).σ.mat = H.σ.mat ∧
      ∀ Z,(G.atBeta hβ).term Z = H.term Z := by
  let G := (H.atBeta (inv_pos.mpr hβ)).withBound
    (show β⁻¹*(β*J) ≤ J by rw [inv_mul_cancel_left₀ hβ.ne'])
  have ht (Z) : (G.atBeta hβ).term Z = H.term Z := by
    change (β:ℂ) • ((↑β⁻¹:ℂ) • H.term Z) = _
    rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  exact ⟨G,Energy.gibbs_congr (by rw [(G.atBeta hβ).total,H.total];simp only [ht]),ht⟩

end Box

namespace Physical
variable {d R k : ℕ} {β J : ℝ} {Λ : Box 1 d} (H : Λ.Local R J) (hβ : 0 < β)
    (t : ℝ) (V W : Op Λ.Config)

def inserted :=
  (H.atBeta hβ).power (1/4) * H.evolve t W * (H.atBeta hβ).power (1/4)

def otoc := trace (((H.atBeta hβ).power (1/4) * V *
  (H.atBeta hβ).power (1/4) * H.evolve t W)^2)

def twoPoint := trace ((H.atBeta hβ).root * V * (H.atBeta hβ).root * H.evolve t W)

theorem word_eq : (H.atBeta hβ).probeWord (t/β) W = inserted H hβ t W := by
  rw [Box.Local.probeWord,H.clock];rfl

theorem otoc_eq : (H.atBeta hβ).otoc (t/β) V W = otoc H hβ t V W := by
  rw [Box.Local.otoc,H.clock];rfl

theorem twoPoint_eq : (H.atBeta hβ).twoPoint (t/β) V W = twoPoint H hβ t V W := by
  rw [Box.Local.twoPoint,H.clock];rfl

open Box.Local

/-- Width is the actual bond of the emitted train. The run includes all
site tensors plus the two Gaussian rational answers. -/
def Run (d R k : ℕ) (allowed : ℝ → ℝ → Prop) (cost : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (P : Machine) (a : ℕ) (K : ℝ),0 < K ∧
    ∀ β J : ℝ,∀ hβ : 0 < β,0 < J → ∀ (Λ : Box 1 d) (H : Λ.Local R J)
      (ε t : ℝ),0 < ε → ε < 1 → allowed β t →
      let p := precision a Λ.length (β*J) (J*t) ε
      ∀ (V W : Op Λ.Config) (w v₁ v₂ : Word),
      (H.atBeta hβ).centered.Input p (accuracy ε) w →
      ProbeInput k p V v₁ → ProbeInput k p W v₂ →
      ∃ (X Y : Train Λ) (u v : Gaussian) (n : ℕ),
        let l := K*cost β J t (accuracyScale Λ.length ε)
        P.Runs (w ++ fixed p (J*t) ++ v₁ ++ v₂)
          (X.bits ++ Y.bits ++ gaussian u ++ gaussian v) n ∧
        BitBudget Λ.length n l ∧ log X.bond ≤ l ∧ log Y.bond ≤ l ∧
        CkgGap.matHsNorm (X.amplitude - (H.atBeta hβ).staticWord V) ≤ ε ∧
        CkgGap.matHsNorm (Y.amplitude - inserted H hβ t W) ≤ ε ∧
        ‖value u - otoc H hβ t V W‖ ≤ ε ∧ ‖value v - twoPoint H hβ t V W‖ ≤ ε

theorem transfer {allowed : ℝ → Prop} {cost : ℝ → ℝ → ℝ → ℝ}
    {allow : ℝ → ℝ → Prop} {price : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : Input.ProbesAtAll d R k allowed cost)
    (ha : ∀ β t,0 < β → allow β t → allowed (t/β))
    (hc : ∀ β J t x,0 < β → cost (β*J) (t/β) x = price β J t x) :
    Run d R k allow price := by
  obtain ⟨P,a,K,hK,hp⟩ := h
  refine ⟨P,a,K,hK,?_⟩
  intro β J hβ hJ Λ H ε t hε hu ht p V W w v₁ v₂ hw hV hW
  have he := hp (β*J) (mul_pos hβ hJ) Λ (H.atBeta hβ).centered ε (t/β) hε hu (ha _ _ hβ ht)
  have hr : β*J*(t/β)=J*t := by field_simp
  rw [hr] at he
  obtain ⟨X,Y,u,v,n,hP,hB,hX,hY,h₁,h₂,h₃,h₄⟩ := he V W w v₁ v₂ hw hV hW
  rw [hc β J t _ hβ] at hB hX hY
  rw [centered_static] at h₁
  rw [centered_word,word_eq] at h₂
  rw [centered_otoc,otoc_eq] at h₃
  rw [centered_pair,twoPoint_eq] at h₄
  exact ⟨X,Y,u,v,n,hP,hB,hX,hY,h₁,h₂,h₃,h₄⟩
end Physical

end JointAreaLaws
