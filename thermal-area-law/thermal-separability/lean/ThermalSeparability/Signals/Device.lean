import ThermalSeparability.Signals.Canonical

/-! Local approximations of a stationary reset. The old index is
emitted by an exact matrix unit, even for the approximating column. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X] [DecidableEq Y]


structure Device (ρ : State X) (j : Op A →⋆ₐ[ℂ] Op X) (ε : ℝ) where
  actual : A × A → Op X
  near : A × A → Op X
  iso : Iso actual
  fixed : Columns.Stationary ρ actual
  creates : Creates ρ j actual
  localIso : Iso near
  emits : Emits j near
  error : Columns.size ρ (actual-near) ≤ ε

def reshape (V : Matrix (B × A × A) B ℂ) : Op (B × A) :=
  Matrix.of fun i j => V (i.1,i.2,j.2) j.1

omit [DecidableEq B] [DecidableEq A] in
theorem reshape_trace (V : Matrix (B × A × A) B ℂ) :
    matPtrace2 ((reshape V)ᴴ * reshape V) = Vᴴ*V := by
  ext i j : 1
  simp only [matPtrace2,Matrix.mul_apply,conjTranspose_apply,reshape,of_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem tail_trace (C : Type) [Fintype C] [DecidableEq C] (M : Op (B × A)) :
    matPtrace2 (tailOp C B A M) = sndOp C B (matPtrace2 M) := by
  ext ⟨x,b⟩ ⟨y,d⟩ : 1
  rw [tail_eq,snd_eq]
  simp only [matPtrace2,submatrix_apply,Equiv.prodAssoc_apply,kroneckerMap_apply,Finset.mul_sum]

theorem tail_iso {V : Matrix (B × A × A) B ℂ} (h : Vᴴ*V = 1) (C : Type)
    [Fintype C] [DecidableEq C] :
    let M := tailOp C B A (reshape V)
    matPtrace2 (Mᴴ*M) = 1 := by
  intro M
  unfold M
  rw [←embed_star,←map_mul,tail_trace,reshape_trace,h,map_one]

theorem insert (V : Matrix (B × A × A) B ℂ) (M : Op (C × B)) :
    doubled (tailOp C B A (reshape V) * fstOp (C × B) A M) =
    ((1:Op C) ⊗ₖ V) * M := by
  ext ⟨c,b,a,d⟩ j : 1
  simp [doubled,tail_eq,fst_eq,reshape,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,one_apply,ite_mul,mul_ite]

theorem reset_tail (V : Matrix (B × A × A) B ℂ) (C : Type) [Fintype C] [DecidableEq C]
    (i : A × A) :
    reset (tailOp C B A (reshape V)) i = tailOp C B A (reset (reshape V) i) := by
  rw [reset,reset,map_mul]
  congr 1
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩ : 1
  rw [snd_eq,tail_eq,snd_eq]
  simp only [submatrix_apply,Equiv.prodAssoc_apply,kroneckerMap_apply,one_apply,Prod.mk.injEq]
  split_ifs <;> simp <;> tauto

theorem device {ρ : State ((C × B) × A)} (h : ρ.Faithful) :
    ∃ D : Device ρ (sndOp (C × B) A) (√(kms ρ)),
      ∀ i, ∃ M, D.near i = tailOp C B A M := by
  obtain ⟨V,hv,he⟩ := vector_recovery ρ
  let M := tailOp C B A (reshape V)
  have hp : matPtrace2 (Mᴴ*M) = 1 := tail_iso hv C
  have q : Columns.size ρ (reset (exactMap ρ) - reset M) ≤ √(kms ρ) := by
    rw [reset_error h,← doubled_hs]
    have e : doubled (ρ.eval sqrt - M * fstOp (C × B) A ((left ρ).eval sqrt)) =
        doubled (ρ.eval sqrt) - ((1:Op C) ⊗ₖ V) * (left ρ).eval sqrt := by
      rw [←insert];rfl
    rw [e]
    exact le_sqrt_of_sq_le he
  refine ⟨⟨_,_,exact_iso h,stationary h,creates h,iso hp,emits hp,q⟩,fun i => ?_⟩
  exact ⟨_,reset_tail V C i⟩

variable {ρ : State X} {j : Op A →⋆ₐ[ℂ] Op X} {ε : ℝ}

def Device.weaken (D : Device ρ j ε) {δ : ℝ} (h : ε ≤ δ) : Device ρ j δ :=
  { D with error := D.error.trans h }

def rename (e : Y ≃ X) (F : A × A → Op X) := fun i => renameOp e (F i)

omit [DecidableEq A] in
theorem renamed_iso {F : A × A → Op X} (h : Iso F) (e : Y ≃ X) : Iso (rename e F) := by
  apply Iso.of_sum
  simp only [rename,←embed_star,←map_mul,←map_sum,h.sum,map_one]

omit [DecidableEq A] in
theorem renamed_err (e : Y ≃ X) (F G : A × A → Op X) :
    Columns.size (ρ.relabel e) (rename e F - rename e G) = Columns.size ρ (F-G) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change Columns.size _ _ ^ 2 = Columns.size _ _ ^ 2
  rw [size_sum,size_sum,State.relabel_eval]
  refine sum_congr rfl fun i _ => ?_
  change matHsNorm ((F i-G i).submatrix e e * (ρ.eval sqrt).submatrix e e)^2 =
    matHsNorm ((F i - G i) * ρ.eval sqrt)^2
  rw [submatrix_mul_equiv,hs_reindex]

def Device.relabel (D : Device ρ j ε) (e : Y ≃ X) (k : Op A →⋆ₐ[ℂ] Op Y)
    (eq : ∀ M, renameOp e (j M) = k M) : Device (ρ.relabel e) k ε where
  actual := rename e D.actual
  near := rename e D.near
  iso := renamed_iso D.iso _
  fixed := by
    rw [Columns.Stationary,State.relabel_mat]
    change ∑ i, renameOp e (D.actual i) * renameOp e ρ.mat * (renameOp e (D.actual i))ᴴ =
      renameOp e ρ.mat
    simp only [←embed_star,←map_mul,←map_sum]
    exact congrArg _ D.fixed
  creates := by
    intro a b
    rw [←eq,State.relabel_eval,State.relabel_mat]
    change (∑ c, renameOp e (D.actual (a,c)) * renameOp e ρ.mat * (renameOp e (D.actual (b,c)))ᴴ) =
      renameOp e (ρ.eval sqrt) * _ * renameOp e (ρ.eval sqrt)
    simp only [←embed_star,←map_mul,←map_sum,D.creates a b]
  localIso := renamed_iso D.localIso _
  emits := by
    intro a b
    rw [←eq]
    simp only [rename,←embed_star,←map_mul,←map_sum,D.emits a b]
  error := (renamed_err e _ _).le.trans D.error

end ThermalSeparability.Signals
