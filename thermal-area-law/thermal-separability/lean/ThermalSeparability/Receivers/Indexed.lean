import ThermalSeparability.Receivers.Projection
import ThermalSeparability.Separable.Tests

/-! An explicit array version of the monogamy inequality. The i-th
register is kept by tracing out every coordinate other than i. -/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W E X Y : Type} [Fintype R] [Fintype W] [Fintype E] [Fintype X] [Fintype Y]
  [DecidableEq R] [DecidableEq W] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  {n d : ℕ} {q h : ℝ}

def slot (Y : Type) (i : Fin (n+1)) : Y × (Fin n → Y) ≃ (Fin (n+1) → Y) :=
  Fin.insertNthEquiv (fun _ => Y) i

omit [Fintype R] [DecidableEq R] [DecidableEq Y] in
theorem skip_first (T : Op (R × (Fin (n+2) → Y))) (i : Fin (n+1)) :
    read R (slot Y i) (read R (rev (slot Y (0:Fin (n+2)))) T) =
    read R (slot Y i.succ) T := by
  ext a b : 1
  rw [read_apply]
  conv_rhs =>
    rw [read_apply,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y)),Fintype.sum_prod_type,sum_comm]
  simp_rw [read_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change T (_,Fin.insertNth 0 v (Fin.insertNth i a.2 u))
      (_,Fin.insertNth 0 v (Fin.insertNth i b.2 u)) =
    T (_,Fin.insertNth i.succ a.2 (Fin.cons v u))
      (_,Fin.insertNth i.succ b.2 (Fin.cons v u))
  rw [Fin.insertNth_succ_cons,Fin.insertNth_succ_cons,Fin.insertNth_zero',Fin.insertNth_zero']

theorem panel (f : Fin (n+1) → Panel R Y) (hf : ∀ i, Family R d 1 (f i)) :
    ∃ g : Panel R (Fin (n+1) → Y), Family R d (n+1) g ∧
      ∀ X, g X = ∑ i, f i (read R (slot Y i) X) := by
  induction n with
  | zero =>
    have k := Family.join (slot Y (0:Fin 1)) (hf 0) Family.idle
    refine ⟨_,k,?_⟩
    intro X
    simp [plus]
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := ih (fun i => f i.succ) (fun i => hf _)
    have k := Family.join (slot Y (0:Fin (n+2))) (hf 0) hg
    rw [Nat.add_comm 1] at k
    refine ⟨_,k,fun X => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [plus,LinearMap.add_apply,LinearMap.comp_apply,e,skip_first]

def receiver (ρ : State (R × (Fin (n+1) → Y))) (i : Fin (n+1)) :=
  part ρ (slot Y i)

theorem indexed (ρ : State (R × (Fin (n+1) → Y))) (M : Fin (n+1) → Op (R × Y))
    (h : Fin (n+1) → ℝ) (hm : ∀ i, Admissible (M i)) (hh : ∀ i, productBound (M i) (h i)) :
    ∑ i, (max 0 (((receiver ρ i).mean (M i)).re-h i))^2 ≤ 80*mutualInfo ρ := by
  let q := fun i => advantage ((receiver ρ i).mean (M i)).re (h i)
  obtain ⟨g,hg,k⟩ := panel (d:=Fintype.card Y) (fun i => mark (M i) (q i) (h i))
    (fun i => Family.leaf _ _ _ le_rfl (hm i) (hh i) (le_max_left _ _))
  apply le_trans _ (monogamy hg ρ)
  rw [k]
  exact le_of_eq (sum_congr rfl fun i _ => by
    have e := (mark_opt (M i) (h i) (receiver ρ i)).symm
    rw [receiver,part_mat] at e
    exact e)

end ThermalSeparability.Receivers
