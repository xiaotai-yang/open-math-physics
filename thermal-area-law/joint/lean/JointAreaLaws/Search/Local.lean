import JointAreaLaws.Search.Mesh

/-! A local search with explicit precision, step count and query count. The comparison potential is used only to prove the guarantee. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch
variable {I T A B : Type} [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  {L : Op (A × T)} {R : Op (B × T)} {V : Op T} {h r : ℝ}
  {P : Mesh I T} {idx : List I}

def minimizes (idx : List I) (s : Counts I → ℤ) (n : ℕ) := run (neighbors idx) s n 0

omit [Fintype I] in
theorem search_count (idx : List I) (s : Counts I → ℤ) (n : ℕ) :
    (minimizes idx s n).2 ≤ n*(2*idx.length+1) :=
  run_steps _ _ (fun x => (menu_size idx x).le) _ _

theorem near_min (hl : L.IsHermitian) (hr : R.IsHermitian)
    (hi : ∀ i,i ∈ idx) (hh : 0 < h)
    (hv : V.IsHermitian) (hp : P.Represents V)
    {x : Counts I} (hc : ‖V - P.point h x‖ ≤ r)
    (hs : Settled (neighbors idx) (P.objective L R h) (h^2) x) :
    P.objective L R h x ≤ loss L R V + Fintype.card I*(2*r*((2+6)*h)) := by
  let U := P.point h x
  let D := Energy.ofHermitian _ (couple_h hl (P.hermitian h x))
  let G := Energy.ofHermitian _ (couple_h hr (P.hermitian h x).neg)
  have hd : D.mat = couple L U := Energy.ofHermitian_mat _ _
  have hg : G.mat = couple R (-U) := Energy.ofHermitian_mat _ _
  obtain ⟨z,hz,hv'⟩ := hp h x
  have he := tangent D G hd hg hl hr hv
  rw [show V-U = ∑ i,(z i:ℂ) • P.gen i from hv',difference_linear] at he
  have hr' := (norm_nonneg _).trans hc
  refine settle_linear hs hh (by norm_num) (by positivity) (fun i => difference D G (P.gen i))
    (fun i => changeAt x i 1) (fun i => changeAt x i (-1)) ?_ ?_ z
    (fun i => (hz i).trans (by gcongr)) he
  · intro i
    refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨i,hi i,rfl⟩),?_⟩
    rw [Mesh.objective,P.update,Int.cast_one,mul_one]
    exact trial D G hd hg (P.herm i) (P.unit i) h
  intro i
  refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨i,hi i,rfl⟩),?_⟩
  have ht := trial D G hd hg (P.herm i) (P.unit i) (-h)
  rw [Complex.ofReal_neg,neg_sq,neg_mul,← sub_eq_add_neg] at ht
  rw [Mesh.objective,P.update,Int.cast_neg,Int.cast_one,mul_neg,mul_one]
  exact ht

theorem local_search (hl : L.IsHermitian) (hr : R.IsHermitian)
    (D : Energy A) (G : Energy B) (hi : ∀ i,i ∈ idx) (hh : 0 < h) (hh' : h ≤ 1)
    (hv : V.IsHermitian) (hp : P.Represents V)
    (hr' : ‖V‖ + 2*radius L R D G ≤ r)
    (hstep : Fintype.card I*(2*r*((2+6)*h)) ≤ 1)
    {n : ℕ} (hn : radius L R D G < n*h^2)
    (s : Counts I → ℤ)
    (hs : ∀ y, ‖P.point h y‖ ≤ 2*radius L R D G+1 →
      |P.objective L R h y - h^2*s y| ≤ h^2) :
    let x := (minimizes idx s n).1
    ‖P.point h x‖ ≤ 2*radius L R D G ∧
    P.objective L R h x ≤ loss L R V + 1 := by
  let q := P.objective L R h
  have ha : Accurate (neighbors idx) s q (q 0) (h^2) :=
    fun x hx y hy => hs _ (P.neighbor_bound hl hr D G idx hh hh' hx hy)
  have he (y : Counts I) (_ : q y ≤ q 0) : q 0 < q y + n*h^2 := by
    have ht := coercive hl hr D G (P.hermitian h y)
    unfold q Mesh.objective
    rw [P.origin];linarith
  obtain ⟨hx,ht⟩ := settled (sq_pos_of_pos hh) ha n _ le_rfl he
  have hb := P.bounded hl hr D G hx
  have hm := near_min hl hr hi hh hv hp
    ((norm_sub_le _ _).trans ((add_le_add le_rfl hb).trans hr')) ht
  exact ⟨hb,hm.trans (add_le_add le_rfl hstep)⟩


end JointAreaLaws.Search
