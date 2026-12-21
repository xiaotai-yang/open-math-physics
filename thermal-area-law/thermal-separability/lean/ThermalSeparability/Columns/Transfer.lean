import ThermalSeparability.Rotation.Uniform

/-! The comparison map is an isometry on arbitrary rectangular
amplitudes. Moving a physical unitary to the mirror costs just the
two square-root commutators. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

open MeasureTheory Powers
variable {V W : ℂ → I → Op X} {r t v : ℝ} {z : ℂ}

variable {P : Powers.Site X}

def send (ρ : State X) (P : Powers.Site X) (D : I → Op P.L) :=
  rightAmp ρ (extend P (fun i => invRoot (P.red ρ) * D i))

omit [DecidableEq I] in
theorem send_iso (h : ρ.Faithful) (P : Powers.Site X) (D : I → Op P.L) :
    matHsNorm (send ρ P D) = matHsNorm (col D) := by
  let M := fun i => invRoot (P.red ρ)*D i
  have he : rightAmp (P.red ρ) M = col D := by
    rw [rightAmp]
    congr 1;funext i
    unfold M invRoot
    rw [←cp_half,←Matrix.mul_assoc,cp_mul,add_neg_cancel,cp_full _ (P.faithful h),one_mul]
  change matHsNorm (rightAmp ρ (extend P M)) = _
  rw [right_size,extend_reverse,size_extend,←right_size,he]

omit [Fintype I] [DecidableEq I] in
theorem recovery_eq (ρ : State X) (P : Powers.Site X) (F : I → Op X) :
    recovery ρ P F = send ρ P (fun i => localize P F i * (P.red ρ).eval sqrt) := by
  unfold recovery send switched
  simp only [Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem recovery_sub (ρ : State X) (P : Powers.Site X) (F G : I → Op X) :
    recovery ρ P (F-G) = recovery ρ P F - recovery ρ P G := by
  unfold recovery rightAmp
  rw [← col_sub];congr 1;funext i
  simp only [extend,switched,localize,Pi.sub_apply,map_sub,Matrix.mul_sub,Matrix.sub_mul]

omit [DecidableEq I] in
theorem recovery_size (h : ρ.Faithful) (k : Within P F) : matHsNorm (recovery ρ P F) = size ρ F := by
  rw [recovery_eq,send_iso h,col_mul]
  exact (size_extend ρ P (localize P F)).symm.trans (congrArg _ k.extend_local)

omit [DecidableEq I] in
theorem remove_error (h : ρ.Faithful) (k : Within P F) (l : Within P G) :
    gap ρ P G ≤ gap ρ P F + 2*size ρ (F-G) := by
  have e := hs_triangle (amp ρ G) (amp ρ F) (recovery ρ P G)
  have g := hs_triangle (amp ρ F) (recovery ρ P F) (recovery ρ P G)
  rw [hs_flip (amp ρ G) (amp ρ F)] at e
  rw [←recovery_sub,recovery_size h (k.sub l)] at g
  unfold gap size at *
  rw [amp_sub] at *
  linarith

omit [Fintype I] [DecidableEq I] in
theorem send_mul (ρ : State X) (P : Powers.Site X) (D : I → Op P.L) (U : Op P.L) :
    send ρ P (fun i => D i * U) = send ρ P D * P.inc U := by
  unfold send rightAmp extend
  rw [← col_mul];congr 1;funext i
  dsimp only
  rw [←Matrix.mul_assoc, map_mul,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem send_sub (ρ : State X) (P : Powers.Site X) (D M : I → Op P.L) :
    send ρ P (D-M) = send ρ P D - send ρ P M := by
  unfold send rightAmp extend
  rw [←col_sub];congr 1;funext i
  simp only [Pi.sub_apply,Matrix.mul_sub,map_sub]

omit [DecidableEq I] in
theorem Within.iso (k : Within P F) (h : Iso F) : Iso (localize P F) := by
  have e (M N : Op P.L) (he : P.inc M = P.inc N) : M = N := by
    have t := congrArg (pull P) he
    rwa [pull_inc,pull_inc] at t
  apply Iso.of_sum
  apply e
  rw [map_sum,map_one]
  have b := congrArg (fun G => ∑ i, (G i)ᴴ * G i) k.extend_local
  dsimp only [extend] at b
  simp only [map_mul,embed_star]
  exact b.trans h.sum

omit [Fintype I] [DecidableEq I] in
theorem Within.mul (k : Within P F) (h : P.Contains U) : Within P (fun i => F i * U) :=
  fun i => (k i).mul h

omit [Fintype I] [DecidableEq I] in
theorem Within.local_mul (k : Within P F) (M : Op P.L) :
    localize P (fun i => F i * P.inc M) = fun i => localize P F i * M := by
  funext i
  obtain ⟨T,e⟩ := k i
  simp only [localize,←e,←map_mul,pull_inc]

omit [DecidableEq I] in
theorem send_comm (h : ρ.Faithful) (k : Within P F) (hf : Iso F) (M : Op P.L) :
    matHsNorm (recovery ρ P (fun i => F i * P.inc M) - recovery ρ P F * P.inc M) =
      matHsNorm (M * (P.red ρ).eval sqrt - (P.red ρ).eval sqrt * M) := by
  rw [recovery_eq,recovery_eq,k.local_mul,←send_mul,←send_sub,send_iso h]
  have e : ∀ X Y : Op P.L,
      (fun i => localize P F i * X * Y) - (fun i => localize P F i * Y * X) =
        fun i => localize P F i * (X*Y-Y*X) := by
    intro X Y;funext i;rw [Pi.sub_apply,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [e,col_mul,(k.iso hf).apply]

omit [DecidableEq I] in
theorem mirror (h : ρ.Faithful) (k : Within P F) (hf : Iso F) (hu : U ∈ unitaryGroup _ ℂ)
    (hs : P.Contains U) :
    gap ρ P F ≤ gap ρ P (fun i => F i * U) + 2*matHsNorm (U*ρ.eval sqrt-ρ.eval sqrt*U) := by
  obtain ⟨M,rfl⟩ := hs
  have hm : M ∈ unitaryGroup _ ℂ := by
    have e := congrArg (pull P) (unitaryGroup_conjTranspose_mul hu)
    rw [←embed_star,←map_mul,←map_one P.inc,pull_inc,pull_inc] at e
    exact mem_unitaryGroup_iff'.mpr e
  have e := send_comm h k hf M
  have a := Rotation.commutator_mono h P hm
  rw [←e] at a
  have d := le_of_sq_le_sq a (matHsNorm_nonneg _)
  let G := fun i => F i*P.inc M
  have b : matHsNorm (amp ρ G - amp ρ F * P.inc M) =
      matHsNorm (P.inc M*ρ.eval sqrt-ρ.eval sqrt*P.inc M) := by
    unfold amp G
    rw [col_mul,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_sub,hf.apply]
  have s := hs_triangle (amp ρ F * P.inc M) (amp ρ G) (recovery ρ P F * P.inc M)
  have r := hs_triangle (amp ρ G) (recovery ρ P G) (recovery ρ P F * P.inc M)
  rw [hs_flip (amp ρ F * P.inc M) (amp ρ G),b,←Matrix.sub_mul,matHsNorm_mul_unitary_right hu] at s
  change gap ρ P F ≤ gap ρ P G + _
  unfold gap G at *
  linarith only [r,s,d]

end ThermalSeparability.Columns
