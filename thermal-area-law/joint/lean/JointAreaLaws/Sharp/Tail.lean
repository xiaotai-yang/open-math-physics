import JointAreaLaws.ComplexCuts

/-! A minor estimate above a threshold yields a low-rank approximant with a small projective residual. The threshold and the residual are independent parameters. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Sparse (p : ℝ) (X : Op (ι × κ)) (r : ℕ) (δ : ℝ) :=
  ∃ Y, Short Y r ∧ Cheap p (X-Y) δ

def SmallMinors (q : ℝ) (X : Op (ι × κ)) (r : ℕ) (B : ℝ) :=
  ∀ P : Pivot (sample q X),r < P.size → P.mass ≤ (B / (P.size:ℝ)^3)^P.size

variable {p q B : ℝ} {X Y : Op (ι × κ)} {r n : ℕ}

theorem Sparse.mono {δ δ' : ℝ} (h : Sparse p X r δ) (hr : r ≤ n) (he : δ ≤ δ') :
    Sparse p X n δ' := by
  obtain ⟨M,⟨α,i,L,R,hl,hx⟩,hc⟩ := h
  exact ⟨M,⟨α,i,L,R,hl.trans hr,hx⟩,hc.mono he⟩

theorem Sparse.smul {δ : ℝ} (hp : 0 < p) (h : Sparse p X r δ) (z : ℂ) :
    Sparse p (z • X) r (‖z‖*δ) := by
  obtain ⟨M,⟨α,i,L,R,hl,hx⟩,hc⟩ := h
  refine ⟨z • M,⟨α,i,fun a => z • L a,R,hl,?_⟩,?_⟩
  · simp only [hx,Finset.smul_sum,smul_kronecker]
  rw [← smul_sub];exact hc.smul hp z

theorem SmallMinors.approx (h : SmallMinors q X r B) (hb : 0 < B) (hn : r ≤ n) :
    ∃ Y : Op (ι × κ), Short Y n ∧
      ∀ L R, ‖sample q X L R - sample q Y L R‖ ≤ B / ((n:ℝ)+1)^3 := by
  obtain ⟨P,hn,hP⟩ := Pivot.approximate (sample q X) n
    (show 0 < B / ((n:ℝ)+1)^3 by positivity) (by
      intro Q hq
      have k := h Q (by omega)
      rwa [hq,Nat.cast_add,Nat.cast_one] at k)
  refine ⟨P.tensor,⟨_,P.fin,P.lFactor,P.rFactor,hn,rfl⟩,fun L R => ?_⟩
  rw [P.sample_tensor];exact hP _ _

theorem SmallMinors.reduce (h : SmallMinors q X r B) (hb : 0 < B)
    (hp : 1 < p) (hpq : 1/p + 1/q = 1) (hn : r ≤ n)
    (hy : Short Y n) (e : ∀ L R, ‖sample q X L R - sample q Y L R‖ ≤ B/((n:ℝ)+1)^3) :
    Sparse p Y r (16*B*(1-1/((n:ℝ)+1))) := by
  induction n,hn using Nat.le_induction generalizing Y with
  | base =>
    refine ⟨Y,hy,?_⟩
    rw [sub_self]
    have hh : 1/((r:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨_,⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simp,rfl⟩,by
      simp only [Fintype.sum_empty];exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)⟩
  | succ n hn ih =>
    obtain ⟨Z,hz,ez⟩ := h.approx hb hn
    obtain ⟨W,hw,hc⟩ := ih hz ez
    have hδ : 0 ≤ 2*(B/((n:ℝ)+1)^3) := by positivity
    have ha := cheap_of_short hp hpq (hy.sub hz) hδ (by
      intro L R
      rw [sample,Matrix.mul_sub,trace_sub]
      change ‖sample q Y L R - sample q Z L R‖ ≤ _
      have he := e L R
      rw [Nat.cast_succ] at he
      have hle : B / ((n:ℝ)+1+1)^3 ≤ B / ((n:ℝ)+1)^3 := by gcongr;linarith
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (sample q X L R) _).trans
        (add_le_add (by rw [norm_sub_rev];exact he.trans hle) (ez L R)))
    refine ⟨W,hw,?_⟩
    have hu := ha.add hc
    rw [sub_add_sub_cancel,Nat.cast_add,Nat.cast_succ] at hu
    apply hu.mono
    rw [Nat.cast_succ]
    field_simp
    nlinarith [sq_nonneg (n:ℝ)]

theorem SmallMinors.tail (h : SmallMinors q X r B) (hb : 0 < B)
    (hp : 1 < p) (hpq : 1/p+1/q = 1) : Sparse p X r (16*B) := by
  obtain ⟨L,R,e,_,_⟩ := schmidt_decomposition X
  let n := Fintype.card (ι × ι)+r
  have hs : Short X n := ⟨_,inferInstance,L,R,by unfold n;omega,e⟩
  have ht := h.reduce hb hp hpq (show r ≤ n by unfold n;omega) hs
    (fun _ _ => by rw [sub_self,norm_zero];positivity)
  exact ht.mono le_rfl (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))


end JointAreaLaws
