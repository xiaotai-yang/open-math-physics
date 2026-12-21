import ThermalSeparability.Strip.Coordinates

/-! Each one-copy term sees exactly the same physical cuts on the
replicated lattice. This keeps the interaction cost linear in the
number of copies even though the block size is growing. -/
noncomputable section
namespace ThermalSeparability.Strip
open Matrix Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {D d l p R : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

open Typical

theorem disjoint_end (i : ℕ) : Disjoint A (P.front i)ᶜ :=
  disjoint_left.mpr fun _ h he => mem_compl.mp he (P.front_start i h)

def buffers (i : ℕ) := frame (P.disjoint_end i)
def decline (ρ : State Λ.Config) (i : ℕ) := Λ.cmi ρ A (P.front i)ᶜ

theorem residue_front (ρ : State Λ.Config) (i : ℕ) :
    residue (Λ.onCut A ρ) (P.buffers i) + S (right (Λ.onCut A ρ)) - S (Λ.onCut A ρ) =
      P.decline ρ i := residue_eq (P.disjoint_end i) _

theorem front_before {i j : ℕ} (h : i ≤ j) : (P.buffers i).Before (P.buffers j) :=
  frame_before _ _ fun _ ht => mem_compl.mpr fun hx => mem_compl.mp ht (P.front_mono h hx)

theorem buffer_order {I : List ℕ} (h : I.Pairwise (· ≤ ·)) : ordered P.buffers I :=
  h.imp (fun v => P.front_before v)

abbrev large (m : ℕ) :=
  rails (Fin m → Λ.Basis A) (fun i => parallel m (P.buffers i))

def registerAt {X U V : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U × V ≃ X) {m : ℕ} (i : Fin m) :=
  (sndOp (Fin m → U) ((Fin m → U) × (Fin m → V))).comp
    ((place (simultaneous m U V) i).comp (renameOp e))

abbrev register (Λ : Box D d) (A : Λ.Region) {m : ℕ} (i : Fin m) :=
  registerAt (Λ.split A) i

theorem along {m : ℕ} (k : Fin m) : P.Along (register Λ A k) (P.large m) := by
  constructor
  · intro i X hx
    have h : ((P.buffers i).add (Λ.Basis A)).Contains (splitAt Λ A X) :=
      (add_range (P.disjoint_end i) X).mpr (by rwa [compl_compl])
    have e := (parallelProof m (P.buffers i)).add (Equiv.refl (Fin m → Λ.Basis A))
    exact Powers.Site.Contains.snd (A:=Fin m → Λ.Basis A) (e.inside h k)
  · intro i X hx
    have h : ((P.buffers i).add (Λ.Basis A)).Outside (splitAt Λ A X) :=
      add_outside (P.disjoint_end i) hx
    have e := (parallelProof m (P.buffers i)).add (Equiv.refl (Fin m → Λ.Basis A))
    exact Powers.Site.Outside.add (A:=Fin m → Λ.Basis A) (e.outside h k)

theorem expense {I : List ℕ} (hk : Spaced R I) (hl : ∀ i ∈ I, i+R ≤ l)
    (H : Λ.Local R b) (hb : 0 ≤ b) :
    Expense (Λ.onCut A H.σ) P.buffers I (toll D d R p I.length b) := by
  intro m
  have hv := Budget.sum (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    (P.along i).thermal hk hl H hb)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  have hp : (Λ.onCut A H.σ).Faithful := faithful_relabel H.E.faithful _
  rw [blockState,place_log hp,map_sum]
  have he (i : Fin m) :
      (register Λ A i) (H.σ.eval log) =
        sndOp (Fin m → Λ.Basis A) _ (place (simultaneous m _ _) i ((Λ.onCut A H.σ).eval log)) := by
    rw [Box.onCut,State.relabel_eval]
    rfl
  simp_rw [he] at hv
  exact hv

theorem recursive_bound {i : ℕ} {I J : List ℕ} (hk : Spaced R (I++J))
    (hl : ∀ j ∈ I++J, j+R ≤ l)
    (ho : (i::(I++J)).Pairwise (· ≤ ·)) {w : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1/2) (hI : I.length*w = 1/2) (hJ : J.length*w = 1)
    (H : Λ.Local R b) (hb : 0 ≤ b)
    (hm : ∀ j ∈ I++J, P.decline H.σ l ≤ P.decline H.σ j) :
    P.decline H.σ l ≤ (P.decline H.σ i - P.decline H.σ l)/2 +
      8*toll D d R p (I++J).length b*w^2 := by
  let μ := Λ.onCut A H.σ
  let a := residue μ (P.buffers l)
  have x (j) (hj : j ∈ I++J) : a ≤ residue μ (P.buffers j) := by
    have e := hm j hj
    rw [←P.residue_front,←P.residue_front] at e
    unfold a μ
    linarith only [e]
  have e := entropy_difference (show μ.Faithful from faithful_relabel H.E.faithful _)
    x (P.buffer_order ho) hw hw' hI hJ (P.expense hk hl H hb) (toll_nonneg hb)
  unfold a μ at e
  linarith only [e,P.residue_front H.σ i,P.residue_front H.σ l]

end ThermalSeparability.Strip
