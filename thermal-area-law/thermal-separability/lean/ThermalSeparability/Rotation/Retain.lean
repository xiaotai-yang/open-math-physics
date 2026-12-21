import ThermalSeparability.Columns.Readout

/-! Retaining the old A-label recovers the original observable A
exactly. On the other edge the same readout has the smaller
canonical marginal, including every site of the retained mirror. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

omit [Nonempty A] in
theorem matrix_entry (M : Op (A × B)) (d b : A) (x y : A × B) :
    (Mᴴ * link B (d,b) * M) x y = ∑ k, star (M (d,k) x) * M (b,k) y := by
  simp [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,link_apply,ite_and,ite_mul,mul_ite]

omit [Nonempty A] in
theorem split_label (D : Op (A × B)) (d b : A) :
    ∑ a, (link B (a,d))ᴴ * D * link B (a,b) =
      fstOp A B (Matrix.single d b 1) * sndOp A B (matPtrace1 D) := by
  rw [fst_snd]
  have e (a : A) (x y : A × B) :
      ((link B (a,d))ᴴ * D * link B (a,b)) x y =
        if d=x.1 ∧ b=y.1 then D (a,x.2) (a,y.2) else 0 := by
    rw [link_adj]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,link_apply,ite_and,ite_mul,mul_ite]
    split_ifs <;> rfl
  ext x y : 1
  simp only [Matrix.sum_apply,e,kroneckerMap_apply,single_apply,matPtrace1]
  split_ifs <;> simp_all

omit [Nonempty A] in
theorem paired_emits {D : Op (A × B)} {M : Op B}
    (h : matPtrace1 (Dᴴ*D) = 1) (k : M ∈ unitaryGroup B ℂ) :
    Emits (fstOp A B) (paired D (sndOp A B M)) := by
  intro d b
  have e : ∀ a, (paired D (sndOp A B M) (a,d))ᴴ * paired D (sndOp A B M) (a,b) =
      (sndOp A B M)ᴴ * ((link B (a,d))ᴴ * (Dᴴ * D) * link B (a,b)) * sndOp A B M := by
    intro a
    simp only [paired,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [e]
  rw [←Matrix.sum_mul,←Matrix.mul_sum,split_label,h,map_one,mul_one,
    Matrix.mul_assoc, fst_snd,←snd_fst,←Matrix.mul_assoc,
    unitaryGroup_conjTranspose_mul (embed_unitary _ k),one_mul]

theorem link_embed (P : Powers.Site B) (M : Op A) :
    fstOp A B M = (P.add A).inc (fstOp A P.L M) := by
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  rw [P.add_apply,fst_eq,fst_eq,kroneckerMap_apply,kroneckerMap_apply]
  have he : x = y ↔ (P.split.symm x).1 = (P.split.symm y).1 ∧
      (P.split.symm x).2 = (P.split.symm y).2 :=
    (P.split.symm.injective.eq_iff).symm.trans Prod.ext_iff
  simp only [one_apply,he]
  split_ifs <;> simp <;> tauto

theorem unit_entry (P : Powers.Site B) (M : Op (A × B)) (a b : A)
    (x y : A × P.L) :
    (∑ g : P.R, (Mᴴ * link B (b,a) * M)
      ((P.add A).split (y,g)) ((P.add A).split (x,g))) =
    gram (retain (M.submatrix (P.add A).split (P.add A).split)) (a,x) (b,y) := by
  let e : ((A × P.L) × P.R) ≃ (A × B) := (P.add A).split
  let f (k : B) (g : P.R) := star (M (b,k) (e (y,g))) * M (a,k) (e (x,g))
  simp_rw [matrix_entry]
  change (∑ g, ∑ k, f k g) = _
  rw [sum_comm,← Equiv.sum_comp P.split]
  change (∑ d : P.L × P.R, ∑ g, f (P.split d) g) =
    ∑ j : ((P.L × P.R) × P.R), M (e ((a,j.1.1),j.1.2)) (e (x,j.2)) *
      star (M (e ((b,j.1.1),j.1.2)) (e (y,j.2)))
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => sum_congr rfl fun g _ => ?_
  rw [mul_comm];rfl

theorem full_emit {F : A × A → Op (A × B)} (h : Emits (fstOp A B) F)
    (ρ : State (A × B)) (P : Powers.Site B) :
    gram (readout (P.add A) (amp ρ F)) =
      gram (retain ((ρ.relabel (P.add A).split).eval sqrt)) := by
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  rw [emits_amp _ h,State.relabel_eval]
  exact unit_entry P _ a b x y

theorem small_emit {F : A × A → Op (A × B)} (h : Emits (fstOp A B) F)
    (k : Within (P.add A) F) (hp : ρ.Faithful) :
    gram (readout (P.add A) (recovery ρ (P.add A) F)) =
      gram (retainSmall (((P.add A).red ρ).eval sqrt)) := by
  have hl := emits_local h k (link_embed P)
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  rw [emits_recovery hp hl]
  let M : Op (A × P.L) := ((P.add A).red ρ).eval sqrt
  change (Mᴴ * link P.L (b,a) * M) y x = gram (retainSmall M) (a,x) (b,y)
  rw [matrix_entry,gram,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem canonical_drop {F : A × A → Op (A × B)} (h : Emits (fstOp A B) F)
    (k : Within (P.add A) F) (hf : Iso F) (hp : ρ.Faithful) :
    kms (ρ.relabel (P.add A).split) ≤ 2*Columns.gap ρ (P.add A) F := by
  let M := readout (P.add A) (amp ρ F)
  let N := readout (P.add A) (recovery ρ (P.add A) F)
  have a : matHsNorm M = 1 := (readout_hs ..).trans (hf.size_eq _)
  have b : matHsNorm N = 1 := (readout_hs ..).trans ((recovery_size hp k).trans (hf.size_eq _))
  have e : matHsNorm (M-N) = Columns.gap ρ (P.add A) F := by
    unfold M N
    rw [←readout_sub,readout_hs];rfl
  have g := gram_error M N
  rw [a,b,e,one_add_one_eq_two] at g
  unfold M N at g
  rw [full_emit h,small_emit h k hp] at g
  exact g

end ThermalSeparability.Rotation
