import ThermalSeparability.Receivers.Projection

/-!
# Repeated bipartite tests

An arbitrary order of tensor factors inside either laboratory is
allowed. A test can be brought to the front of both registers while
the remaining test is still a repetition.
-/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {U V A B E F X Y : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
  [Fintype E] [Fintype F] [Fintype X] [Fintype Y]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] [DecidableEq X] [DecidableEq Y]

def splitState (ρ : State (A × B)) (p : U × E ≃ A) (q : V × F ≃ B) :=
  regroup (ρ.relabel (p.prodCongr q))

theorem split_entry (ρ : State (A × B)) (p : U × E ≃ A) (q : V × F ≃ B)
    (i j : U × V) :
    (left (splitState ρ p q)).mat i j =
      ∑ x, ∑ y, ρ.mat (p (i.1,x), q (i.2,y)) (p (j.1,x), q (j.2,y)) := by
  rw [left_mat,splitState,regroup,State.relabel_mat,State.relabel_mat]
  simp only [matPtrace2,Fintype.sum_prod_type]; rfl

theorem split_left (ρ : State (A × B)) (p : U × E ≃ A) (q : V × F ≃ B) :
    (left (splitState ρ p q)).mat = readL V p (read A q ρ.mat) := by
  ext i j : 1
  rw [split_entry]
  rfl

theorem split_right (ρ : State (A × B)) (p : U × E ≃ A) (q : V × F ≃ B) :
    (right (splitState ρ p q)).mat = readL F (rev p) (read A (rev q) ρ.mat) := by
  rw [right_mat,splitState,regroup,State.relabel_mat,State.relabel_mat]
  ext i j : 1
  simp only [matPtrace1,Fintype.sum_prod_type,readL_apply,read_apply]
  rfl

def exchange (p : U × E ≃ A) :
    U × (X × E) ≃ X × A :=
  ((Equiv.prodAssoc U X E).symm.trans
    ((Equiv.prodComm U X).prodCongr (Equiv.refl E))).trans
      ((Equiv.prodAssoc X U E).trans ((Equiv.refl _).prodCongr p))

theorem reassociate_head (ρ : State ((U × A) × (V × B))) (p : U × E ≃ A) (q : V × F ≃ B) :
    (left (splitState ρ (exchange (X := U) p) (exchange (X := V) q))).mat =
      (left (splitState (right (regroup ρ)) p q)).mat := by
  ext i j : 1
  rw [split_entry,split_entry,right_mat,regroup,State.relabel_mat]
  simp only [Fintype.sum_prod_type,matPtrace1,submatrix_apply]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset F))]
  simp_rw [sum_comm (s := (univ : Finset U)) (t := (univ : Finset F))]
  rfl

inductive Copies (G : Op (U × V)) :
    {A B : Type} → [Fintype A] → [Fintype B] → [DecidableEq A] → [DecidableEq B] →
      ℕ → Op (A × B) → Prop where
  | idle {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
      Copies G (A := A) (B := B) 0 1
  | next {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      {n : ℕ} {T : Op (A × B)} (h : Copies G n T) : Copies G (n+1) (together G T)
  | relabel {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
      [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
      {n : ℕ} {T : Op (A × B)} (h : Copies G n T) (p : X ≃ A) (q : Y ≃ B) :
      Copies G n (T.submatrix (p.prodCongr q) (p.prodCongr q))

variable {M G : Op (U × V)} {n : ℕ} {T : Op (A × B)}

theorem Copies.zero (ht : Copies G n T) (hn : n = 0) : T = 1 := by
  induction ht with
  | idle => rfl
  | next => simp at hn
  | relabel h p q ih => rw [ih hn,submatrix_one_equiv]

/-- A concrete first pair, the test on the remaining pairs and its score. -/
def Found (G M : Op (U × V)) (T : Op (A × B)) (n : ℕ)
    (ρ : State (A × B)) (b : ℝ) : Prop :=
  ∃ (E F : Type) (_ : Fintype E) (_ : Fintype F) (_ : DecidableEq E) (_ : DecidableEq F)
    (p : U × E ≃ A) (q : V × F ≃ B) (L : Op (E × F)) (k : ℕ),
    n = k+1 ∧ Copies G k L ∧ T.submatrix (p.prodCongr q) (p.prodCongr q) = together G L ∧
    ((left (splitState ρ p q)).mean M).re ≤ b

theorem Found.next {ρ : State ((U × A) × (V × B))} {h : ℝ}
    (hf : Found G M T n (right (regroup ρ)) h) :
    Found G M (together G T) (n+1) ρ h := by
  obtain ⟨E,F,fe,ff,de,df,p,q,L,k,rfl,hk,he,h⟩ := hf
  let a := exchange (X := U) p
  let b := exchange (X := V) q
  refine ⟨U × E,V × F,inferInstance,inferInstance,inferInstance,inferInstance,a,b,
    together G L,k+1,rfl,hk.next,?_,?_⟩
  · ext ⟨⟨u,i,r⟩,v,j,s⟩ ⟨⟨w,l,t⟩,x,m,y⟩ : 1
    have hh := congrArg (fun Z => Z ((u,r),(v,s)) ((w,t),(x,y))) he
    change G (i,j) (l,m) * T (p (u,r),q (v,s)) (p (w,t),q (x,y)) =
      G (u,v) (w,x) * (G (i,j) (l,m) * L (r,s) (t,y))
    change T (p (u,r),q (v,s)) (p (w,t),q (x,y)) = G (u,v) (w,x)*L (r,s) (t,y) at hh
    rw [hh];ring
  · unfold a b
    rw [State.mean,reassociate_head]
    exact h

end ThermalSeparability.Repetition
