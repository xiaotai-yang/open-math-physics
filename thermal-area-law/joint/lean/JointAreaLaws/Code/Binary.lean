import JointAreaLaws.Code.Digits

/-! A uniform binary recursion rule, halving one or two nonnegative integers at each step. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A : Type} [Format A] {C : Context I}
    {x y : I → ℕ} {b : I → Bool}

theorem advance (n m k : ℕ) :
    (decide (high n k ≠ 0) || decide (high m k ≠ 0)) = token k (max n.size m.size) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,ne_eq,high_done,token]
  omega

theorem Calc.paired (hx : Calc C x) (hy : Calc C y) (F : I → ℕ → ℕ → A)
    (hs : ∀ (J : Type) (D : Context J) (f : J → I) (u v : J → ℕ),Extension C D f →
      (∀ i,u i ≤ x (f i)) → (∀ i,v i ≤ y (f i)) →
      Size D.r u → Size D.r v → Size D.r (fun i => F (f i) (u i) (v i)))
    (hz : Calc C (fun i => F i 0 0))
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (u v : J → ℕ),Extension C D f →
      (∀ i,u i ≤ x (f i)) → (∀ i,v i ≤ y (f i)) →
      (∀ i,u i ≠ 0 ∨ v i ≠ 0) →
      Calc D u → Calc D v → Calc D (fun i => F (f i) (u i).div2 (v i).div2) →
      Calc D (fun i => F (f i) (u i) (v i))) :
    Calc C fun i => F i (x i) (y i) := by
  let n i := max (x i).size (y i).size
  let S i k := (high (x i) k,high (y i) k)
  let V i k := F i (S i k).1 (S i k).2
  have hn : Small C.r n := (hx.size.nat.add hy.size.nat).mono fun _ => max_le
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have ha := high_size hx.size n
  have hb := high_size hy.size n
  have hv : Sized C.r n V :=
    hs _ _ _ _ _ (Extension.pull C (owner (n := n))) (fun _ => high_le _ _)
      (fun _ => high_le _ _) ha hb
  have h₀ : Calc C (fun i => S i 0) := (hx.pair hy).congr fun _ => by simp [S]
  have hr : Calc C (fun i => V i 0) := by
    apply Calc.recursive hn S V h₀ (ha.pair hb) hv
    · intro J D f k he hk hc
      exact (hc.fst.nonzero.or hc.snd.nonzero).congr fun i => advance _ _ _
    · intro J D f k he hk hc
      exact (hc.fst.half.pair hc.snd.half).congr fun _ => by simp [S,high_succ]
    · intro _
      apply hz.congr;intro i
      have h₁ := (high_done (x i) (n i)).mpr (le_max_left _ _)
      have h₂ := (high_done (y i) (n i)).mpr (le_max_right _ _)
      simp only [V,S,h₁,h₂]
    intro J D f k he hk hc hr
    have hm (j) : (S (f j) (k j)).1 ≠ 0 ∨ (S (f j) (k j)).2 ≠ 0 := by
      have ht := hk j
      simp only [S,ne_eq,high_done]
      unfold n at ht;omega
    apply hf _ _ f _ _ he (fun _ => high_le _ _) (fun _ => high_le _ _) hm hc.fst hc.snd
    exact hr.congr fun _ => by simp [V,S,high_succ]
  exact hr.congr fun _ => by simp [V,S]

theorem Calc.halving (hx : Calc C x) (F : I → ℕ → A)
    (hs : ∀ (J : Type) (D : Context J) (f : J → I) (u : J → ℕ),Extension C D f →
      (∀ i,u i ≤ x (f i)) → Size D.r u → Size D.r (fun i => F (f i) (u i)))
    (hz : Calc C (fun i => F i 0))
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (u : J → ℕ),Extension C D f →
      (∀ i,u i ≤ x (f i)) → (∀ i,u i ≠ 0) →
      Calc D u → Calc D (fun i => F (f i) (u i).div2) → Calc D (fun i => F (f i) (u i))) :
    Calc C fun i => F i (x i) := by
  apply hx.paired hx (fun i u _ => F i u) (fun J D f u _ he hu _ hh _ => hs J D f u he hu hh) hz
  intro J D f u v he hu hv hn hc hd hr
  apply hc.nonzero.cases
  · exact hf _ _ _ _ (he.restrict _) (fun j => hu j.val) (fun j => of_decide_eq_true j.property)
      (hc.restrict _) (hr.restrict _)
  exact ((he.restrict (fun j => decide (u j ≠ 0) ≠ true)).lift hz).congr fun j => by
    have h : u j.val = 0 := by simpa using j.property
    rw [h]


end JointAreaLaws.Code
