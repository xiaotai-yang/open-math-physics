import Gibbs.Open3.Footprints

/-! # Short terms absorbed into the large-object energy -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Optional
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {d r : ℕ} {Λ : Region d} {A U V : Finset α} {B L : Finset β}
  {f u : α → Region d} {k : β → Region d}
  {cost : Finset α → ℝ} {g : β → Finset α → ℝ}

def absorb (cost : Finset α → ℝ) (g : β → Finset α → ℝ) (L : Finset β)
    (U : Finset α) := cost U * exp (∑ b ∈ L, g b U)

structure Reads (A : Finset α) (B : Finset β) (u : α → Region d)
    (k : β → Region d) (g : β → Finset α → ℝ) : Prop where
  zero : ∀ b ∈ B, g b ∅ = 0
  skip : ∀ b ∈ B, ∀ U ⊆ A, ∀ V ⊆ A, (∀ a ∈ V, ¬Touches u (k b) a) →
    g b (U ∪ V) = g b U

structure Cover (Λ : Region d) (A : Finset α) (L : Finset β) (u f : α → Region d)
    (k : β → Region d) (r : ℕ) : Prop where
  small : ∀ b ∈ L, Small (k b) r
  sub : ∀ a ∈ A, u a ⊆ Λ
  grow : ∀ a ∈ A, hood Λ (u a) r ⊆ f a

omit [DecidableEq α] [DecidableEq β] in
lemma Cover.include_support (h : Cover Λ A L u f k r) (a) (i : a ∈ A) : u a ⊆ f a :=
  (sub_hood (h.sub a i)).trans (h.grow a i)

omit [DecidableEq β] in
lemma Reads.absent (h : Reads A B u k g) {b} (i : b ∈ B)
    (v : V ⊆ A) (j : ∀ a ∈ V, ¬Touches u (k b) a) : g b V = 0 := by
  simpa only [empty_union,h.zero b i] using h.skip b i ∅ (empty_subset _) V v j

omit [DecidableEq β] in
lemma Reads.additive (h : Reads A L u k g) (c : Cover Λ A L u f k r)
    (i : U ⊆ A) (j : V ⊆ A) (t : Remote (overlap f) U V) {b} (l : b ∈ L) :
    g b (U ∪ V) = g b U + g b V := by
  by_cases p : ∀ a ∈ U, ¬Touches u (k b) a
  · rw [union_comm,h.skip _ l _ j _ i p,h.absent l i p,zero_add]
  push Not at p
  obtain ⟨a,o,x,e,s⟩ := p
  have q : ∀ v ∈ V, ¬Touches u (k b) v := by
    rintro v w ⟨y,z,j'⟩
    exact t _ o _ w (.inr ⟨y,c.grow a (i o) (mem_hood.mpr
      ⟨c.sub v (j w) j',x,s,c.small b l _ e _ z⟩),c.include_support v (j w) j'⟩)
  rw [h.skip _ l _ i _ j q,h.absent l j q,add_zero]

omit [DecidableEq β] in
theorem build (c : Cover Λ A L u f k r) (h : Reads A L u k g) (l : Reads A B u k g)
    (p : Factors (overlap f) A cost) :
    Local (overlap (Sum.elim f k)) A B (absorb cost g L) g := by
  constructor
  · intro U i V j e
    have t : Remote (overlap f) U V := by
      intro x z y w a
      apply e _ z _ w
      exact a.imp (congrArg Sum.inl) id
    rw [absorb,p U i V j t,sum_congr rfl (fun _ b => h.additive c i j t b),
      sum_add_distrib,exp_add,mul_mul_mul_comm]
    rfl
  intro b q U i V j e
  apply l.skip _ q _ i _ j
  rintro a z ⟨x,w,v⟩
  exact e _ z (.inr ⟨x,w,c.include_support _ (j z) v⟩)

omit [DecidableEq α] in
theorem absorb_full (cost : Finset α → ℝ) (g : β → Finset α → ℝ)
    (i : Disjoint L B) :
    full (absorb cost g L) g B = full cost g (L ∪ B) := by
  funext U
  rw [full,full,absorb,sum_union i,exp_add,mul_assoc]

end Gibbs.Open3.Optional
