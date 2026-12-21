import JointAreaLaws.Channel.Node

/-! Local accuracy from either a single weak evolution or a real interpolation grid. All choices of admissible scan decisions are covered. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process
variable {d k n m j : ℕ} [NeZero d] {J X Y Z A B : Type} [Fintype J] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {t u v δ ε x D w s : ℝ} {z : ℂ}

def Realized (n : ℕ) (P : Data d J X Y Z) (G : Energy (X × Y × Z)) (z : ℂ) (a : ℝ) :=
  ∃ F,Shows (P.packet n) F ∧ Bound history (F - trajectory (Fin (ticks n)) G z) a

omit [NeZero d] [Nonempty Y] [Nonempty Z] in
theorem Realized.mono {P : Data d J X Y Z} {G : Energy (X × Y × Z)} {a b : ℝ}
    (h : Realized n P G z a) (hab : a ≤ b) : Realized n P G z b :=
  let ⟨F,hF,hg⟩ := h; ⟨F,hF,hg.mono hab⟩

def localLoss (n : ℕ) (t u v ε x : ℝ) :=
  Node.allowance n t u v ε + ticks n * (2*x^2)*exp (ticks n*x)

variable {G : Energy (Space A B W × Y × Z)} {Q : Node d (Space A B W) Y Z}

theorem direct (h : Q.Good n t u v δ)
    (hb : Scan.Budget (Space A B W) k n d m (u+v+t) δ ε)
    (he : Expansion Q.gate ((-z) • G.mat) x) :
    Realized n (Q.data n) G z (localLoss n t u v ε x) := by
  refine ⟨Q.result n,Q.shows n,?_⟩
  have hw := (h.error hb).add (weak_error (I := Fin (ticks n)) he)
  rw [Fintype.card_fin,raw,sub_add_sub_cancel] at hw
  exact hw

def coefficient (D : ℝ) (z : ℂ) (j : ℕ) (a : Fin (2*j+1)) :=
  Sampling.factor j (2*j) a.val (Sampling.image D z)

def sampled (n : ℕ) (D : ℝ) (z : ℂ) (j : ℕ) (P : ℕ → Node d X Y Z) :=
  Data.combine (coefficient D z j) (fun a => (P a.val).data n)

def filterLoss (j : ℕ) (w a : ℝ) := 2^(29*j)*a + 2*exp (-w)

theorem interpolate (hG : 0 ≤ G.mat) (hs : 0 ≤ s) (hD : 0 < D) (hz : 0 < z.re)
    (hk : Sampling.gap D z*(w+Sampling.gap D z) ≤ j) (hw : 2*w ≤ j) (hp : 0 < j)
    (hb : Scan.Budget (Space A B W) k n d m (u+v+t) δ ε)
    (P : ℕ → Node d (Space A B W) Y Z) (h : ∀ i ≤ 2*j,(P i).Good n t u v δ)
    (he : ∀ i ≤ 2*j,Expansion (P i).gate
      ((-((s:ℂ)*Sampling.node D (2*j) i)) • G.mat) x) :
    Realized n (sampled n D z j P) G (s*z) (filterLoss j w (localLoss n t u v ε x)) := by
  let F i := (P i).result n
  refine ⟨filterHistory D z j F,?_,?_⟩
  · rw [filterHistory,← Fin.sum_univ_eq_sum_range]
    exact Data.combine_shows (coefficient D z j) (P := fun a => (P a.val).data n)
      (F := fun a => (P a.val).result n) (fun _ => Node.shows _ _)
  have hε : 0 ≤ ε := le_trans (by have := hb.threshold;positivity) hb.drop
  have hu := filtered hG hs hD hz hk hw hp F (a := Node.allowance n t u v ε)
    (by unfold Node.allowance;positivity) (fun i hi => ⟨(P i).gate,he i hi,(h i hi).error hb⟩)
  rw [Fintype.card_fin] at hu
  exact hu


end JointAreaLaws.Channel
