import ThermalSeparability.Typical.Truncate

/-! Reading off a sum of local entropies from a nested factorization.
At each step discard only the transported high-eigenvalue subspace.
The trace estimates apply to every projection of the indicated rank. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

variable {ε k s : ℝ} {F : Word A} {L J : Plan A} {V U : Matrix A B ℂ}

inductive Reading (ρ : State A) (ε : ℝ) : Plan A → ℝ → Prop
  | nil : Reading ρ ε [] 0
  | cons {f : Slot A} {L : Plan A} {k s : ℝ}
      (positive : 0 < f.u (1/2)) (quiet : Quiet (f.D.red ρ) k ε)
      (tail : Reading ρ ε L s) : Reading ρ ε (f::L) (f.u (1/2)*k+s)

theorem Reading.append (h : Reading ρ ε L k) (g : Reading ρ ε J s) :
    Reading ρ ε (L++J) (k+s) := by
  induction h with
  | nil => simpa
  | cons p q _ ih => rw [add_assoc,List.cons_append];exact .cons p q ih

theorem Reading.truncate (h : Reading ρ ε L k) (e : shape F = L) (hf : Good F)
    (hn : Nested L) (hv : gram V = ρ.mat) (he : 0 ≤ ε)
    (hs : ∀ p ∈ L, p.D.Contains X) :
    ∃ D : Op A, ‖D‖ ≤ 1 ∧ matHsNorm (V-D*V) ≤ L.length*ε ∧
      ‖D*(X*product F)‖ ≤ ‖X‖*exp (levy F (1/2)-k) := by
  induction h generalizing F X with
  | nil =>
    have hx : F = [] := by simpa [shape] using e
    subst F
    letI := nonempty_state ρ
    refine ⟨1,le_of_eq (norm_one),?_,?_⟩
    · simp [matHsNorm,matHsNormSq,matInner]
    · simp
  | @cons f L k s hu hq _ ih =>
    obtain ⟨⟨r,C⟩,G,rfl,er,eg⟩ := List.map_eq_cons_iff.mp e
    change r = f at er
    subst r
    rw [good_cons] at hf
    rw [Nested,List.pairwise_cons] at hn
    obtain ⟨Q,hQ,hM,hp,hb⟩ := trim hq (C:=C) hf.1 hu (hs f List.mem_cons_self)
    let Y := (1-Q) * (X * f.D.inc C)
    have hy : f.D.Contains Y := (under _ hM).mul ((hs _ List.mem_cons_self).mul ⟨_,rfl⟩)
    obtain ⟨D,hd,ha,hg⟩ := ih eg hf.2 hn.2 (X:=Y) (fun p h => hy.mono (hn.1 p h))
    refine ⟨D*(1-Q),(norm_mul_le _ _).trans
      (mul_le_one₀ hd (norm_nonneg _) hQ.compl.contract),?_,?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (cascade hd _).trans (add_le_add ha (left_error hv hQ hp he))
    · have v := hg.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
      rw [mul_assoc ‖X‖,←exp_add,show fee (f.u (1/2)) C - f.u (1/2)*k + (levy G (1/2) - s) =
        fee (f.u (1/2)) C + levy G (1/2) - (f.u (1/2)*k + s) by ring] at v
      unfold Y at v
      rw [product_cons,levy_cons]
      simp only [Matrix.mul_assoc] at v ⊢
      exact v

omit [DecidableEq B] in
theorem gram_bound {D T Z : Op A} (hz : Z.PosDef)
    (h : gram U ≤ push T Z) :
    matHsNorm (D*U) ≤ ‖D*T‖ * √Z.trace.re := by
  let P := hermFn hz.1 sqrt
  have hp : gram P = Z := by
    unfold P
    rw [gram,(hermFn_isHermitian _ _).eq,hermFn_sqrt_sq hz.posSemidef]
  have k : matHsNorm P = √Z.trace.re := by rw [←hp,gram_trace,sqrt_sq (matHsNorm_nonneg _)]
  calc
    _ ≤ matHsNorm (D*T*P) := by
      apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
      rw [←gram_trace,←gram_trace,gram_rotate,gram_rotate,hp]
      apply trace_mono_re
      change push D (gram U) ≤ push (D*T) Z
      rw [push_mul];exact sandwich_left h _
    _ ≤ _ := by rw [←k];exact matHsNorm_mul_le_opNorm_mul_hsNorm _ _

theorem mass_remaining {D : Op A} (h : matHsNorm V = 1) (hd : ‖D‖ ≤ 1)
    (g : matHsNorm (V-D*V) ≤ s) (e : matHsNorm (V-U) + s ≤ 1/2) :
    1/2 ≤ matHsNorm (D*U) := by
  have hv := hs_triangle V (D*U) 0
  rw [sub_zero,sub_zero,h] at hv
  have hu := hs_triangle V (D*V) (D*U)
  rw [← Matrix.mul_sub] at hu
  linarith only [hv,hu,e,g,left_contract (V:=V-U) hd]

theorem Reading.lower [Nonempty A] (h : Reading ρ ε L k)
    (hf : Represents L X F Y) (hn : Nested L) (hv : gram V = ρ.mat) (h₁ : matHsNorm V = 1)
    (hu : gram U ≤ X) (he : 0 ≤ ε) (hs : matHsNorm (V-U) + L.length*ε ≤ 1/2) :
    k ≤ levy F (1/2) + log Y.trace.re / 2 + log 2 := by
  obtain ⟨D,hd,ha,hb⟩ := h.truncate hf.1 hf.2.1 hn hv he (X:=1) (fun _ _ => .one _)
  rw [one_mul,norm_one,one_mul] at hb
  have lt := mass_remaining h₁ hd ha hs
  rw [←hf.2.2.2] at hu
  have e := lt.trans ((gram_bound hf.2.2.1 hu).trans
    (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)))
  have hp := (Complex.pos_iff.mp hf.2.2.1.trace_pos).1
  have ht := log_le_log (by norm_num) e
  rw [log_mul (exp_pos _).ne' (sqrt_pos.mpr hp).ne',log_exp,log_sqrt hp.le,
    log_div (by norm_num) (by norm_num),log_one] at ht
  linarith

end ThermalSeparability.Typical
