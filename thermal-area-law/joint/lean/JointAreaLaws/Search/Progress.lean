import JointAreaLaws.Search.Walk
import JointAreaLaws.Stitch.Split

/-! Finite termination with an approximate value oracle. Scores need be accurate only on the descending sublevel and its neighbors. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X : Type} {δ : ℝ} {menu : X → List X} {score : X → ℤ} {q : X → ℝ}

def Accurate (menu : X → List X) (score : X → ℤ) (q : X → ℝ) (top δ : ℝ) : Prop :=
  ∀ x,q x ≤ top → ∀ y,y = x ∨ y ∈ menu x → |q y - δ*score y| ≤ δ

def Settled (menu : X → List X) (q : X → ℝ) (δ : ℝ) (x : X) :=
  ∀ y ∈ menu x, q x ≤ q y + 6*δ

variable {top : ℝ}

theorem progress (hδ : 0 < δ) (h : Accurate menu score q top δ) (n : ℕ)
    (x : X) (hx : q x ≤ top) :
    let z := (run menu score n x).1
    q z ≤ q x ∧ (Settled menu q δ z ∨ q z + n*δ ≤ q x) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    have hs := test_spec score (score x) (menu x)
    have hh := abs_le.mp (h x hx x (Or.inl rfl))
    cases he : test score (score x) (menu x) with
    | mk y t =>
      rw [he] at hs
      rw [run,he]
      cases y with
      | none =>
        refine ⟨le_rfl,Or.inl ?_⟩
        intro u hu
        change q x ≤ q u + 6*δ
        have hu' := abs_le.mp (h x hx u (Or.inr hu))
        have ht : (score x:ℝ) < score u + 4 := by exact_mod_cast hs.2.2 rfl u hu
        linarith [mul_lt_mul_of_pos_left ht hδ]
      | some y =>
        obtain ⟨hy,he'⟩ := hs.2.1 y rfl
        have hg : (score y:ℝ)+4 ≤ score x := by exact_mod_cast he'
        have hu := abs_le.mp (h x hx y (Or.inr hy))
        have hd : q y + δ ≤ q x := by linarith [mul_le_mul_of_nonneg_left hg hδ.le]
        have ht := (le_add_of_nonneg_right hδ.le).trans hd
        have hk := ih y (ht.trans hx)
        cases hw : run menu score n y with
        | mk z v =>
          simp only [hw] at hk ⊢
          refine ⟨hk.1.trans ht,hk.2.imp_right fun h' => ?_⟩
          rw [Nat.cast_succ];linarith

theorem settled (hδ : 0 < δ) (h : Accurate menu score q top δ) (n : ℕ)
    (x : X) (hx : q x ≤ top) (hn : ∀ y,q y ≤ top → top < q y + n*δ) :
    let z := (run menu score n x).1
    q z ≤ top ∧ Settled menu q δ z := by
  obtain ⟨he,hg⟩ := progress hδ h n x hx
  exact ⟨he.trans hx,hg.resolve_right fun k => (hn _ (he.trans hx)).not_ge (k.trans hx)⟩

theorem settle_linear {I : Type} [Fintype I] {x : X} {p h C R : ℝ}
    (hs : Settled menu q (h^2) x) (hh : 0 < h) (_hc : 0 ≤ C) (hr : 0 ≤ R)
    (d : I → ℝ) (plus minus : I → X)
    (h₁ : ∀ i, plus i ∈ menu x ∧ q (plus i) ≤ q x+h*d i+C*h^2)
    (h₂ : ∀ i, minus i ∈ menu x ∧ q (minus i) ≤ q x-h*d i+C*h^2)
    (z : I → ℝ) (hz : ∀ i,|z i| ≤ R) (hk : q x + ∑ i,z i * d i ≤ p) :
    q x ≤ p + Fintype.card I * (R * ((C+6)*h)) := by
  have he (i) : |d i| ≤ (C+6)*h := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hh
      linarith [(h₁ i).2,hs _ (h₁ i).1]
    apply le_of_mul_le_mul_left _ hh
    linarith [(h₂ i).2,hs _ (h₂ i).1]
  have hl (i) : -(z i*d i) ≤ R * ((C+6)*h) :=
    (neg_le_abs _).trans (by rw [abs_mul];exact mul_le_mul (hz i) (he i) (abs_nonneg _) hr)
  have hsum := sum_le_sum (s := univ) (fun i _ => hl i)
  rw [sum_neg_distrib,sum_const,card_univ,nsmul_eq_mul] at hsum
  linarith


end JointAreaLaws.Search
