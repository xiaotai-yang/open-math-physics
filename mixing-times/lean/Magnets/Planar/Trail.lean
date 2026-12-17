import Magnets.Planar.Rim

/-! # Two escaping dual paths induce a binary label on primal sites -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

def ClosedBy (G F : Net) := ∀ e ∈ G, cross e ∉ F

variable {f g : Marks} {h : Edge 2} {σ : Pt → Bool}

/-- The first dual step crosses the rim. Subsequent steps stay outside. -/
structure Trail (o : Pt) (n : ℕ) (F : Net) (x y : Pt) (h : Edge 2) (f : Marks) : Prop where
  start : x ∈ cube o n
  flux : Flux x y f
  clear : ∀ e ∈ F, f e = false
  rim : ∀ e, Rim o (n+1) e → f e = decide (e = h)

lemma trail (q : G ⊆ axial Λ) (p : ClosedBy G F) (b : x ∈ cube o n)
    (j : e ∈ G) (a : (e = (x,w) ∨ e = (w,x))) (v : linked (away G (cube o n)) w y) :
    ∃ f, Trail o n F x y (cross e) f := by
  obtain ⟨f,u,r⟩ := wire (away_sub.trans q) v
  have t : Flux x w (pulse e) := by
    rcases a with rfl|rfl
    · exact pulse_flux (q j)
    exact (pulse_flux (q j)).reverse
  refine ⟨_,b,t.join u,?_,?_⟩
  · intro i m
    have z : i ≠ cross e := fun l => p e j (l ▸ m)
    have l : f i = false := Bool.eq_false_iff.mpr (by
      intro l
      obtain ⟨w,u,rfl⟩ := r i l
      exact p w (away_sub u) m)
    simp [join,pulse,z,l]
  intro i c
  have l : f i = false := Bool.eq_false_iff.mpr (by
    intro l
    obtain ⟨e,m,rfl⟩ := r i l
    obtain ⟨s,d,t⟩ := mem_away.mp m
    exact outer (q s) d t c)
  simp [join,pulse,l]

structure Labels (o : Pt) (n : ℕ) (Λ : Region 2) (F : Net) (h e : Edge 2)
    (σ : Pt → Bool) : Prop where
  safe : ∀ l ∈ F, ¬ends l ⊆ cube o (n+1) → σ l.1 = σ l.2
  rim : ∀ l ∈ axial Λ, Rim o (n+1) l →
    (σ l.1 ^^ σ l.2) = (decide (l = h) ^^ decide (l = e))

lemma labels (i : IsCube Λ) (l : F ⊆ axial Λ) (a : Trail o n F x y h f)
    (b : Trail o n F w z e g) (u : y ∉ Λ) (v : z ∉ Λ) :
    ∃ σ, Labels o n Λ F h e σ := by
  obtain ⟨r,p,k⟩ := wire (Subset.refl _) (cube_path (Q:=cube o n) ⟨_,_,rfl⟩ a.start b.start)
  obtain ⟨σ,t⟩ := color i u v ((a.flux.reverse.join p).join b.flux)
  refine ⟨σ,?_,?_⟩
  · intro m q s
    have y : r m = false := Bool.eq_false_iff.mpr (by
      intro j
      obtain ⟨e,k,rfl⟩ := k m j
      exact s (inner k).1)
    have j := t _ (l q)
    rw [join,join,a.clear _ q,b.clear _ q,y] at j
    cases d : σ m.1 <;> cases c : σ m.2 <;> simp [d,c] at j ⊢
  intro m q s
  have y : r m = false := Bool.eq_false_iff.mpr (by
    intro j
    obtain ⟨e,k,rfl⟩ := k m j
    exact (inner k).2 s)
  rw [t _ q,join,join,a.rim _ s,b.rim _ s,y,Bool.xor_false]

end Planar
end Magnets
