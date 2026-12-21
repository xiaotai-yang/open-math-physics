import JointAreaLaws.Ray.Information
import JointAreaLaws.Overlap.Exterior

/-! Placing a long lead along a straight line on a common square grid. All cuts below the end are evaluated in this single Hamiltonian. -/
noncomputable section
namespace JointAreaLaws.Ray
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Overlap
variable {m d s w r : ℕ} {t : ℝ}

theorem match_cut (L : Layout (Fin (m+2)) d) (P Q : L.box.Region)
    (i : Fin m) (hd : Disjoint P Q)
    (hp : ∀ a,L.loc a ∈ P ↔ a=0)
    (hq : ∀ a,L.loc a ∈ Q ↔ i.val < a.val) :
    Matches ((relabel i).trans (pathCode L)) P Q := by
  have ha (x y : Cut i) (A : L.box.Region) :
      L.box.Agree A (((relabel i).trans (pathCode L)) x) (((relabel i).trans (pathCode L)) y) ↔
        ∀ a,L.loc a ∈ A → slots m (relabel i x) a = slots m (relabel i y) a := L.agree _ _ _
  refine ⟨hd,fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · simp only [ha,hp,forall_eq,slots_head];rfl
  · rw [ha]
    constructor
    · intro h
      apply Prod.ext
      · funext k
        have he := h k.val.castSucc.succ ((hq _).mpr (Nat.lt_succ_of_le k.property))
        rw [slots_mid,slots_mid] at he
        change paste i x.1.2 x.2.1 k.val = paste i y.1.2 y.2.1 k.val at he
        rwa [after i _ _ _ k.property,after i _ _ _ k.property] at he
      have he := h (Fin.last (m+1)) ((hq _).mpr (by rw [Fin.val_last];omega))
      rw [slots_last,slots_last] at he;exact he
    intro h a he
    have ht := (hq a).mp he
    cases a using Fin.cases with
    | zero => simp at ht
    | succ a =>
      cases a using Fin.lastCases with
      | last =>
        rw [show (Fin.last m).succ=Fin.last (m+1) from rfl,slots_last,slots_last]
        exact congrArg (fun z : Rest i => z.2) h
      | cast k =>
        have hv : i.val ≤ k.val := Nat.le_of_lt_succ ht
        rw [slots_mid,slots_mid]
        change paste i x.1.2 x.2.1 k = paste i y.1.2 y.2.1 k
        rw [after _ _ _ _ hv,after _ _ _ _ hv,h]
  rw [ha]
  have hh (a) : L.loc a ∈ (P ∪ Q)ᶜ ↔ ¬(a=0 ∨ i.val < a.val) :=
    mem_compl.trans (not_congr (mem_union.trans (or_congr (hp a) (hq a))))
  constructor
  · intro h
    funext k
    have he := h k.val.castSucc.succ ((hh _).mpr (by
      have := k.property;simp only [Fin.ext_iff,Fin.val_zero,Fin.val_succ,Fin.val_castSucc];omega))
    rw [slots_mid,slots_mid] at he
    change paste i x.1.2 x.2.1 k.val = paste i y.1.2 y.2.1 k.val at he
    rwa [before _ _ _ _ k.property,before _ _ _ _ k.property] at he
  intro h a he
  have ht := (hh _).mp he
  cases a using Fin.cases with
  | zero => exact (ht (Or.inl rfl)).elim
  | succ a =>
    cases a using Fin.lastCases with
    | last => exact (ht (Or.inr (by simp))).elim
    | cast k =>
      have hv : k.val < i.val := by simp only [Fin.val_succ,Fin.val_castSucc] at ht;omega
      rw [slots_mid,slots_mid]
      change paste i x.1.2 x.2.1 k = paste i y.1.2 y.2.1 k
      rw [before _ _ _ _ hv,before _ _ _ _ hv,h]

theorem transport (L : Layout (Fin (m+2)) d) (P Q : L.box.Region)
    (i : Fin m) (hd : Disjoint P Q) (hp : ∀ a,L.loc a ∈ P ↔ a=0)
    (hq : ∀ a,L.loc a ∈ Q ↔ i.val < a.val) (t : ℝ) :
    L.box.cmi ((lead m t).gibbs.relabel (pathCode L).symm) P Q =
      conditional (state i t) := by
  have he := cmi_transport (state i t) _ (match_cut L P Q i hd hp hq)
  rw [← he]
  apply Box.cmi_congr
  ext x y
  simp [state,State.relabel_mat]

def track (h : s+m+1 ≤ w) (a : Fin (m+2)) : Site (Plan.squareSide w) :=
  fun i => if i=0 then ⟨0,Nat.succ_pos _⟩ else ⟨s+a.val,by unfold Plan.squareSide;omega⟩

theorem track_inj (h : s+m+1 ≤ w) : Function.Injective (track h) := by
  intro x y he
  have hh : s+x.val = s+y.val := congrArg (fun p => (p 1).val) he
  exact Fin.ext (Nat.add_left_cancel hh)

def place (h : s+m+1 ≤ w) : Layout (Fin (m+2)) 2 where
  side := Plan.squareSide w
  loc := track h
  space z := by
    have ht : Subsingleton {i // track h i = z} := ⟨fun i j =>
      Subtype.ext (track_inj h (i.property.trans j.property.symm))⟩
    have hl := Fintype.card_le_one_iff_subsingleton.mpr ht
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans_eq (by simp)

theorem step (h : s+m+1 ≤ w) (e : Fin (m+1)) :
    (place h).box.InRange (bondRegion (place h) e) 1 := by
  have h₁ (i) : ((place h).loc i 0).val = 0 := rfl
  have h₂ (i) : ((place h).loc i 1).val = s+i.val := rfl
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
  all_goals try rw [mem_singleton.mp hx]
  all_goals try rw [mem_singleton.mp hy]
  all_goals rw [Box.distance_two];simp only [h₁,h₂,Fin.val_succ,Fin.val_castSucc,Nat.dist];omega

def target (L : Box 2 d) (s k : ℕ) : L.Region := univ.filter fun x => s+k < (x 1).val

theorem separation (L : Box 2 d) (s : ℕ) {k : ℕ} (hr : r ≤ k+1) :
    ∀ x ∈ L.corner s,∀ y ∈ target L s k,r ≤ L.distance x y := by
  intro x hx y hy
  have hu := (L.corner_mem s x).mp hx
  have hv := (mem_filter.mp hy).2
  rw [Box.distance_two];unfold Nat.dist;omega

theorem uniform (h : s+m+1 ≤ w) (ht : 1 ≤ t) :
    let L := (place h).box
    ∃ H : L.Local 1 t,∀ r : ℕ,1 ≤ r → 4*r < m →
      Plane.constant*exp (-(30*π)*r/t)/(2*t^2)^6 ≤
        L.cmi H.σ (L.corner s) (exterior L (L.corner s) r) := by
  let L := (place h).box
  obtain ⟨H,hH⟩ := embed_lead (place h) (track_inj h) (step h) ht
  refine ⟨H,fun r hr h₁ => ?_⟩
  let i : Fin m := ⟨4*r,h₁⟩
  let Q := target L s i.val
  have hv := separation L s (k := i.val) (r := r) (by unfold i;dsimp;omega)
  have hd : Disjoint (L.corner s) Q := by
    refine disjoint_left.mpr fun x hx hh => ?_
    have := hv x hx x hh;rw [Box.distance_self] at this;omega
  apply le_trans _ (compare H.σ hr hv)
  have ha (a) : (place h).loc a ∈ L.corner s ↔ a=0 := by
    refine (L.corner_mem s ((place h).loc a)).trans ?_
    change 0 ≤ s ∧ s+a.val ≤ s ↔ _
    rw [Fin.ext_iff,Fin.val_zero];omega
  have hb (a) : (place h).loc a ∈ Q ↔ i.val < a.val := by
    refine mem_filter.trans ((and_iff_right (mem_univ _)).trans ?_)
    change s+i.val < s+a.val ↔ _;omega
  rw [Box.cmi_congr hH,transport _ _ _ i hd ha hb]
  exact rate i ht rfl hr


end JointAreaLaws.Ray
