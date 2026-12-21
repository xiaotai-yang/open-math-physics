import JointAreaLaws.Search.Optimize

/-! An overlap may be split while arbitrary additional interactions remain on the far side. The loss does not depend on those interactions. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch Cells
variable {A B C X Y T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype T] [DecidableEq T] [Nonempty T]

def shared (L : Op (A × T)) (R : Op (C × T)) := placeL A C _ L + placeR A C _ R

def padded (R : Op (C × T)) (G : Op (C × B)) := placeL C B _ R + leftOp _ _ G

omit [Nonempty A] [Nonempty C] [Nonempty T] in
theorem shared_h {L : Op (A × T)} {R : Op (C × T)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) : (shared L R).IsHermitian :=
  (embed_hermitian _ hl).add (embed_hermitian _ hr)

omit [Nonempty B] [Nonempty C] [Nonempty T] in
theorem padded_h {R : Op (C × T)} {G : Op (C × B)}
    (hr : R.IsHermitian) (hg : G.IsHermitian) : (padded R G).IsHermitian :=
  (embed_hermitian _ hr).add (embed_hermitian _ hg)

omit [Nonempty B] [Nonempty C] [Nonempty T] in
theorem padded_couple (R : Op (C × T)) (G : Op (C × B)) (U : Op T) :
    padded (couple R U) G = couple (padded R G) U := by
  rw [padded,padded,couple,couple,map_add,Cells.right_eq,placeL_pair,map_one,Cells.right_eq]
  abel

omit [Nonempty A] [Nonempty C] [Nonempty T] in
theorem right_couple (L : Op (A × T)) (R : Op (C × T)) (M : Op T) :
    shared L (couple R M) = total L R M := by
  rw [shared,couple,map_add,total,Cells.right_eq,placeR_pair,map_one,Cells.right_eq,add_assoc]

omit [Nonempty Y] [Nonempty B] [Nonempty C] [Nonempty T] in
theorem padded_extend {Z : Type} [Fintype Z] [DecidableEq Z] (e : T ≃ Y × Z)
    (R : Op (C × Y)) (G : Op (C × B)) :
    padded (extend C e R) G = extend (C × B) e (padded R G) := by
  rw [padded,padded,map_add]
  congr 1
  · obtain ⟨P,Q,he,_⟩ := schmidt_decomposition R
    rw [he,map_sum,map_sum,map_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [extend_pair,placeL_pair,placeL_pair,extend_pair]
  rw [left_eq,left_eq,extend_pair,map_one]

def Window (L : Op (A × T)) (R : Op (C × T)) (c : ℝ) :=
  L.IsHermitian ∧ R.IsHermitian ∧
  ∀ (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (G : Op (C × B)),G.IsHermitian →
    ∃ U : Op T,U.IsHermitian ∧ pressure (couple L U) + pressure (padded (couple R (-U)) G) ≤
      pressure (shared L (padded R G)) + c

theorem window {k u : ℕ} {W : Fin k → Type}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {b : ℝ} {L : Op (A × X)} {R : Op (C × Y)} {M : Op (Space X Y W)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hm : M.IsHermitian)
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : k = 8*(2*u)) :
    Window (extend A (fstView X Y W) L) (couple (extend C (sndView X Y W) R) M)
      (allowance (Space X Y W) b u) := by
  refine ⟨embed_hermitian _ hl,couple_h (embed_hermitian _ hr) hm,?_⟩
  intro B _ _ _ G hg
  obtain ⟨U,hU,_,he⟩ := Stitch.split hl (padded_h hr hg) hm hs hc hu hk
    (zeroEnergy A) (zeroEnergy (C × B))
  refine ⟨U,hU,?_⟩
  rw [padded_couple,padded_couple,padded_extend,right_couple]
  exact he

omit [Nonempty Y] in
theorem pressure_rename {M : Op X} (h : M.IsHermitian) (e : Y ≃ X) :
    pressure (renameOp e M) = pressure M := by
  let E := Energy.ofHermitian _ h
  have he : E.mat = M := Energy.ofHermitian_mat _ _
  rw [← he,logZ,← Energy.relabel_Z E e,← logZ,Energy.relabel_mat];rfl

theorem pressure_combine {M : Op X} {N : Op Y} (h : M.IsHermitian) (g : N.IsHermitian) :
    pressure (combine M N) = pressure M + pressure N := by
  have he := (Energy.ofHermitian _ h).pair_mat (Energy.ofHermitian _ g)
  rw [Energy.ofHermitian_mat,Energy.ofHermitian_mat] at he
  rw [combine,left_eq,right_eq,← he,logZ,Energy.pair_Z,log_mul (Energy.Z_pos _).ne'
    (Energy.Z_pos _).ne',as_energy,as_energy]


end JointAreaLaws.Search
