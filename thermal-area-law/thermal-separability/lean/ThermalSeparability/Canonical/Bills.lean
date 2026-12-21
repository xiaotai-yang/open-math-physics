import ThermalSeparability.Canonical.Windows

/-! Conditional and energy budgets for the two rotation lists. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

variable {K B : ℝ} {i : ℕ}

def EntropyBound (Λ : Box D d) (ρ : State Λ.Config) (M : ℝ) :=
  ∀ A C : Λ.Region, ∀ l p : ℕ, Strip Λ A C l p → 1 ≤ l →
    Λ.cmi ρ A C ≤ M*p/(1+l)

def allowance (D d R : ℕ) (K : ℝ) := 1+K+128*R^2*siteCost D d R

theorem allowance_aux (D d R : ℕ) (hK : 0 ≤ K) :
    1 ≤ allowance D d R K ∧ K ≤ allowance D d R K ∧
      128*R^2*siteCost D d R ≤ allowance D d R K := by
  have hc : 0 ≤ 128*(R:ℝ)^2*siteCost D d R := by unfold siteCost;positivity
  unfold allowance
  constructor
  · linarith
  constructor <;> linarith

theorem info (ρ : State Λ.Config) (h : EntropyBound Λ ρ (K*b)) (hK : 0 ≤ K)
    (hb : 1 ≤ b) (hl : 8*b ≤ l) (hi : l/8 ≤ i) (hi' : i ≤ l) :
    P.decline ρ i ≤ K*p := by
  have e : b ≤ i+1 := by
    have h₁ : l < 8*(i+1) := by omega
    have h₂ : (l:ℝ) < 8*((i:ℝ)+1) := by exact_mod_cast h₁
    linarith
  have hn : 1 ≤ i := by
    have h₁ : (8:ℝ) ≤ l := by linarith
    have h₂ : 8 ≤ l := by exact_mod_cast h₁
    omega
  let F : Strip Λ A (P.front i)ᶜ i p :=
    ⟨P.level,P.lip,P.start,fun _ hx => lt_of_not_ge fun e => mem_compl.mp hx (P.mem_front.mpr e),
      fun j hj hg => P.width j hj (hg.trans hi')⟩
  exact (h _ _ i p F hn).trans ((div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ K*p)]))

theorem partial_toll (hR : 0 < R) (hl : 64*R ≤ l) (_hb : 0 ≤ b) (hs : b ≤ l)
    (hc : 128*R^2*siteCost D d R * p ≤ B) :
    toll D d R p (early R l).length b ≤ B*((early R l).length:ℝ)^2 := by
  let n := (early R l).length
  have e : (l:ℝ) ≤ 64*(R:ℝ)*n := by exact_mod_cast (early_length hR hl).2
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hv : 0 ≤ siteCost D d R := by unfold siteCost; positivity
  unfold toll
  calc
    _ ≤ 2*siteCost D d R*n*(R:ℝ)*p*(64*R*n) :=
      mul_le_mul_of_nonneg_left (hs.trans e) (by positivity)
    _ = 128*R^2*siteCost D d R*p*(n:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem bill_average {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] {σ : State (X × Y)} {Q : Powers.Site Y}
    {L : List (Powers.Site Y)} (hne : L ≠ [])
    (hk : ∀ P ∈ L, Typical.residue σ P - Typical.residue σ Q ≤ B) :
    Rotation.bill σ Q L ≤ B := by
  have e : (L.map (Typical.residue σ)).sum ≤ L.length*(B+Typical.residue σ Q) := by
    clear hne
    induction L with
    | nil => simp
    | cons a L ih =>
      have g := ih (fun P hP => hk _ (List.mem_cons_of_mem _ hP))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [g,hk _ List.mem_cons_self]
  have hp : 0 < (L.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  rw [Rotation.bill,sub_le_iff_le_add,inv_mul_eq_div]
  exact (div_le_iff₀ hp).mpr (by rwa [mul_comm _ (L.length:ℝ)])

theorem cost_to_end (ρ : State Λ.Config) (hp : ρ.Faithful) (dis : Disjoint A C)
    (hi : P.decline ρ i ≤ B) :
    Typical.residue (Λ.onCut A ρ) (P.buffers i) -
      Typical.residue (Λ.onCut A ρ) (frame dis) ≤ B := by
  linarith only [hi,P.residue_front ρ i,residue_eq dis ρ,cmi_pos ρ hp dis]

theorem info_at {ρ : State Λ.Config} (hp : ρ.Faithful) (dis : Disjoint A C)
    (h : ∀ i, l/8 ≤ i → i ≤ l → P.decline ρ i ≤ B)
    (hR : 0 < R) (hl : 64*R ≤ l) :
    Rotation.bill (Λ.onCut A ρ) (frame dis) (manyCuts P R) ≤ B := by
  have e : (manyCuts P R) ≠ [] :=
    List.length_pos_iff.mp ((many_length P R).symm ▸ (early_length hR hl).1)
  apply bill_average e
  intro M hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  obtain ⟨a,b⟩ := early_mem hi
  exact cost_to_end P ρ hp dis (h i a (by omega))

theorem before_end (dis : Disjoint A C) (hi : i ≤ l) :
    (P.buffers i).Before (frame dis) := frame_before _ _ (P.end_outside hi)

theorem early_before (dis : Disjoint A C) (R : ℕ) :
    ∀ M ∈ manyCuts P R, M.Before (frame dis) := by
  intro M hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  obtain ⟨_,k⟩ := early_mem hi
  exact before_end _ _ (by omega)

theorem ends_kms (ρ : State Λ.Config) (dis : Disjoint A C) :
    kms ((Λ.onCut A ρ).relabel ((frame dis).add (Λ.Basis A)).split) = kms (ends Λ ρ dis) := by
  have e : ((Λ.onCut A ρ).relabel ((frame dis).add (Λ.Basis A)).split).mat =
      (ends Λ ρ dis).mat := by
    rw [State.relabel_mat,Box.onCut,State.relabel_mat,ends,State.relabel_mat,submatrix_submatrix]
    have e : (Λ.split A) ∘ ((frame dis).add (Λ.Basis A)).split = endSplit Λ dis := by
      funext x;exact (ends_apply' dis x.1.1 x.1.2 x.2).symm
    rw [e];rfl
  have g {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
      [DecidableEq Z] (σ ν : State ((X × Y) × Z)) (eq : σ.mat = ν.mat) : kms σ = kms ν := by
    have l : (left σ).mat = (left ν).mat := by rw [left_mat,left_mat,eq]
    simp only [kms,canonicalDifference,σ.eval_congr ν eq,(left σ).eval_congr (left ν) l]
  exact g _ _ e

end ThermalSeparability.Canonical
