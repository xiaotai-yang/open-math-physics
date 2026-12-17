import Gibbs.Open3.OptionalBuild

/-! # A sufficient set of finite estimates for the signed expansion -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Optional
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {d r : ℕ} {Λ : Region d} {A U V : Finset α} {B L : Finset β}
  {f u : α → Region d} {k : β → Region d}
  {cost : Finset α → ℝ} {g : β → Finset α → ℝ}

variable {m : α → ℕ} {w : Finset α → ℝ} {K : ℕ}
  {x y z : ℂ} {a b c a' b' : Finset α → ℂ}
  {δ ε e : ℝ} {X Y : Region d}

structure Plan (A : Finset α) (f : α → Region d) (m : α → ℕ) (K : ℕ)
    (w : Finset α → ℝ) where
  label : Type
  B : Finset label
  base : Finset α → ℝ
  logTerm : label → Finset α → ℝ
  k : label → Region d
  n : label → ℕ
  law : full base logTerm B = w
  locality : Local (overlap (Sum.elim f k)) A B base logTerm
  paid : Z (Signed.tilted (Sum.elim (fun a => (m a : ℝ)) (fun b => (n b : ℝ)))
    (weight base logTerm)) (A.disjSum B) ≤ exp 3
  width : ∀ a ∈ A, Small (f a) (K * m a)
  span : ∀ b ∈ B, Small (k b) (K * n b)

def lift (β : Type) (a : Finset α → ℂ) (U : Finset (α ⊕ β)) := a U.toLeft

omit [DecidableEq α] [DecidableEq β] in
lemma bounded (h : Signed.Bounded A a) :
    Signed.Bounded (A.disjSum B) (lift β a) :=
  fun _ i => h _ (left_sub i)

lemma depends (h : Signed.Depends A (Touches f X) a) :
    Signed.Depends (A.disjSum B) (Touches (Sum.elim f k) X) (lift β a) := by
  intro S i T j t
  rw [lift,lift,toLeft_union]
  exact h _ (left_sub i) _ (left_sub j) (fun ⟨x,u,v⟩ => t ⟨_,mem_toLeft.mp u,v⟩)

omit [DecidableEq α] [DecidableEq β] in
lemma close (h : ∀ U ⊆ A, ‖a U - b U‖ ≤ δ) {v : Finset (α ⊕ β) → ℝ} :
    Signed.Close (A.disjSum B) v (lift β a) (lift β b) δ :=
  fun _ i _ => h _ (left_sub i)

theorem Plan.mixes (p : Plan A f m K w) (s : 1 ≤ Z w A) (l : Apart r X Y)
    (d : Signed.Depends A (Touches f (hood Λ X (r/4))) a')
    (d' : Signed.Depends A (Touches f (hood Λ Y (r/4))) b')
    (i : Signed.Bounded A a)
    (i' : Signed.Bounded A a') (j' : Signed.Bounded A b')
    (v : ∀ U ⊆ A, ‖a U - a' U‖ ≤ δ) (v' : ∀ U ⊆ A, ‖b U - b' U‖ ≤ ε)
    (q : ∀ U ⊆ A, ‖c U - a U * b U‖ ≤ e)
    (h : 0 ≤ δ) (h' : 0 ≤ ε) (h'' : 0 ≤ e)
    (u : Signed.Evaluates A w a x) (u' : Signed.Evaluates A w b y)
    (u'' : Signed.Evaluates A w c z) :
    ‖z-x*y‖ ≤ (e+2*(δ+ε)+2*exp (-(speed K * r)))*(exp 3)^2 := by
  rw [← p.law] at u u' u'' s
  have width (x) (i : x ∈ A.disjSum p.B) :
      Small (Sum.elim f p.k x) (K * Sum.elim m p.n x) := by
    cases x with
    | inl x => exact p.width x (inl_mem_disjSum.mp i)
    | inr x => exact p.span x (inr_mem_disjSum.mp i)
  have cost : (fun x => ((Sum.elim m p.n x : ℕ) : ℝ)) =
      Sum.elim (fun a => (m a : ℝ)) (fun b => (p.n b : ℝ)) := by
    funext x
    cases x <;> rfl
  have z0 : 1 ≤ Z (weight p.base p.logTerm) (A.disjSum p.B) := by rwa [sum]
  have k := overlap_span width l Λ
  rw [cost] at k
  exact Signed.approximate p.locality.factors (depends d) (depends d') (bounded i)
    (bounded i') (bounded j') (close v) (close v') (close (b := fun U => a U * b U) q)
    k (fun x _ => by cases x <;> simp) p.paid h h' h'' z0 (eval a u) (eval b u') (eval c u'')

end Gibbs.Open3.Optional
