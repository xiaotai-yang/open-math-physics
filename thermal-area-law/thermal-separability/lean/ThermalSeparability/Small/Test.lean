import ThermalSeparability.Small.Filter

/-! A single observable can be transferred using only a reference
the size of the first party. Apply duality separately to both signs. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

def Capped (σ : State Y) (N : Op (A × Y)) (ε : ℝ) :=
  ∀ X : Op (A × Y), X.PosSemidef → matPtrace1 X ≤ σ.mat →
    evaluation (pt N) X ≤ X.trace.re + ε

omit [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y] in
theorem pt_herm {N : Op (A × Y)} (h : N.IsHermitian) : (pt N).IsHermitian := by
  ext i j : 1
  exact congrArg (fun X => X (j.1,i.2) (i.1,j.2)) h.eq

theorem upper {σ : State Y} {N : Op (A × Y)} (hN : N.IsHermitian)
    (hp : Capped σ N ε) (he : 0 < ε) :
    ∃ W : Op Y, W.PosSemidef ∧ pt N ≤ 1 + sndOp A Y W ∧ (σ.mean W).re ≤ 2*ε := by
  obtain ⟨W,hW,k,v⟩ := dominate σ ((pt_herm hN).sub isHermitian_one) he (by
    intro X hX t
    change (trace ((pt N-1)*X)).re ≤ ε
    rw [Matrix.sub_mul,one_mul,trace_sub,Complex.sub_re]
    exact sub_le_iff_le_add'.mpr (hp X hX t))
  exact ⟨W,hW,sub_le_iff_le_add'.mp k,v⟩

theorem majorant {σ : State Y} {N : Op (A × Y)} (hN : N.IsHermitian)
    (hp : Capped σ N ε) (hn : Capped σ (-N) ε) (he : 0 < ε) :
    ∃ Z : Op Y, Z.PosSemidef ∧ Covers (sndOp A Y (1+Z)) (pt N) ∧
      (σ.mean Z).re ≤ 4*ε := by
  obtain ⟨V,hV,k,v⟩ := upper hN hp he
  obtain ⟨W,hW,j,w⟩ := upper hN.neg hn he
  have a : 0 ≤ sndOp A Y V := (onFactor_psd _ hV).nonneg
  have b : 0 ≤ sndOp A Y W := (onFactor_psd _ hW).nonneg
  refine ⟨V+W,hV.add hW,?_,?_⟩
  · rw [map_add,map_add,map_one]
    exact ⟨k.trans (add_le_add le_rfl (le_add_of_nonneg_right b)),
      j.trans (add_le_add le_rfl (le_add_of_nonneg_left a))⟩
  · rw [State.mean_add,Complex.add_re];linarith

def adjust (P : Op Y) (N : Op (A × Y)) := (sndOp A Y P)ᴴ * N * sndOp A Y P

theorem adjust_pt (P : Op Y) (N : Op (A × Y)) : pt (adjust P N) = adjust P (pt N) := by
  ext i j : 1
  simp [pt,adjust,snd_eq,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ),Finset.sum_mul]

theorem adjust_herm (P : Op Y) {N : Op (A × Y)} (h : N.IsHermitian) :
    (adjust P N).IsHermitian := by
  rw [adjust,IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

theorem admissible {P Z : Op Y} {N : Op (A × Y)} (h : HermTest N)
    (hu : Pᴴ * (1+Z) * P = 1) (hk : Pᴴ * P ≤ 1)
    (hZ : Covers (sndOp A Y (1+Z)) (pt N)) :
    Admissible (adjust P N) := by
  refine ⟨adjust_herm P h.1,?_,?_⟩
  · have e := (embed_norm (sndOp A Y) P).trans (rect_norm (unit_diagonal hk))
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((norm_mul_le _ _).trans (mul_le_one₀ (by rw [l2_opNorm_conjTranspose];exact e)
        (norm_nonneg _) h.2)) (norm_nonneg _) e)
  · rw [adjust_pt]
    apply bounded (adjust_herm P (pt_herm h.1))
    have g := cover_sandwich hZ (sndOp A Y P)
    rw [←embed_star,←map_mul,←map_mul,hu,map_one,embed_star] at g
    exact g

theorem adjust_error [Nonempty A] [Nonempty Y] {P Z : Op Y} {N : Op (A × Y)} (h : HermTest N)
    (hk : Pᴴ * P ≤ 1) (he : (P-1)ᴴ*(P-1) ≤ Z)
    (ρ : State (A × Y)) (hp : ((right ρ).mean Z).re ≤ δ) :
    |(ρ.mean N).re-(ρ.mean (adjust P N)).re| ≤ 2*√δ := by
  have b := (tr_pair_le _ h.2).trans (gentle hk he ρ hp)
  rw [map_sub,eval_mean] at b
  have e : evaluation N (sndOp A Y P*ρ.mat*(sndOp A Y P)ᴴ) = (ρ.mean (adjust P N)).re := by
    change (trace (N * _)).re = _
    rw [trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (sndOp A Y P),State.mean,adjust]
    simp only [Matrix.mul_assoc]
  rwa [e] at b



theorem transfer {ρ τ : State (A × Y)} (hr : (right τ).mat = (right ρ).mat)
    (ht : PPTClose ρ.mat τ.mat δ)
    {N : Op (A × Y)} (hN : HermTest N) (hp : Capped (right ρ) N ε)
    (hn : Capped (right ρ) (-N) ε) (he : 0 < ε) :
    evaluation N (ρ.mat-τ.mat) ≤ δ + 4*√(4*ε) := by
  letI := (nonempty_state ρ).map Prod.fst
  letI := (nonempty_state ρ).map Prod.snd
  obtain ⟨Z,hZ,hz,k⟩ := majorant hN.1 hp hn he
  obtain ⟨P,_,hu,hk,hi⟩ := normalize hZ
  have g : evaluation (adjust P N) (ρ.mat-τ.mat) ≤ δ :=
    ht _ (admissible hN hu hk hz)
  rw [map_sub,eval_mean,eval_mean] at g ⊢
  have e : ((right τ).mean Z).re ≤ 4*ε := by rw [State.mean,hr];exact k
  linarith only [g,(abs_le.mp (adjust_error hN hk hi ρ k)).2,
    (abs_le.mp (adjust_error hN hk hi τ e)).1]

abbrev extend (A C E : Type) [Fintype A] [Fintype C] [Fintype E]
    [DecidableEq A] [DecidableEq C] [DecidableEq E] := onFactor (Equiv.prodAssoc A C E).symm

theorem extend_mean (ρ : State (A × C × E)) (M : Op (A × C)) :
    ρ.mean (extend A C E M) = (pairLeft ρ).mean M := by
  rw [pairLeft,left_mean,←ρ.relabel_mean (Equiv.prodAssoc A C E) (extend A C E M)]
  simp [extend,onFactor_apply,submatrix_submatrix]

def Estimate (A : Type) [Fintype A] [DecidableEq A] (σ : State (C × E)) (ε : ℝ) :=
  ∀ M : Op (A × C), HermTest M → Capped σ (extend A C E M) ε

theorem convert_pair {ρ : State (A × C × E)} (hρ : FixedPPT ρ δ)
    (hs : Estimate A (right ρ) ε) (he : 0 < ε) :
    Approx (pairLeft ρ) (δ+4*√(4*ε)) := by
  letI := nonempty_state (pairLeft ρ)
  obtain ⟨τ,g,a,b,k⟩ := hρ
  refine ⟨pairLeft τ,pairLeft_sep g,by rw [pairLeft_ref,pairLeft_ref,a],
    by rw [pairLeft_right,pairLeft_right,left_mat,left_mat,b],?_⟩
  obtain ⟨M,hM,hm,t⟩ := trace_witness ((pairLeft ρ).psd.1.sub (pairLeft τ).psd.1)
  have hn := hs (-M) ⟨hM.neg,by rwa [norm_neg]⟩
  rw [map_neg] at hn
  have α := transfer b k ⟨embed_hermitian _ hM,(embed_norm _ _).trans hm⟩
    (hs M ⟨hM,hm⟩) hn he
  rw [map_sub,eval_mean,eval_mean,extend_mean,extend_mean] at α
  rwa [←t,map_sub,eval_mean,eval_mean]

end ThermalSeparability.Small
