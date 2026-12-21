import JointAreaLaws.Input.Address
import JointAreaLaws.Input.Precision
import JointAreaLaws.Code.Gaussian

/-! Exact row-major lookup for valid coordinates. All arithmetic uses the same signed binary grid as the external encoding. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d p : ℕ} {Λ : Box 1 d} {Z : Λ.Region} {M : Op Λ.Config}

theorem matrix_get {A : Type} {n m : ℕ} (f : Fin n → Fin m → A) (i : Fin n) (j : Fin m) :
    ((List.ofFn fun i => List.ofFn (f i)).flatten)[i.val*m+j.val]? = some (f i j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun a => ?_) i
    · rw [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.getElem?_append_left
        (by rw [List.length_ofFn];exact j.isLt),List.getElem?_eq_getElem
        (by rw [List.length_ofFn];exact j.isLt),List.getElem_ofFn]
    rw [Fin.val_succ,List.getElem?_append_right (by rw [List.length_ofFn,Nat.succ_mul];omega),
      List.length_ofFn,Nat.succ_mul,show a.val*m+m+j.val-m = a.val*m+j.val by omega]
    exact ih (fun i => f i.succ) a

def Table.entry (d : ℕ) (T : Table) (i j : ℕ) : Entry :=
  (T.2[i*d^T.1.length+j]?).getD 0

def Table.read (d p : ℕ) (T : Table) (i j : ℕ) := Shadow.read p (T.entry d i j)

theorem lookup (p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) (i j : Fin (d^Z.card)) :
    (record p Z M).entry d i j = localEntry p Z M i j := by
  rw [Table.entry,record]
  simp only [sites_length]
  rw [matrix_get (fun i j : Fin (d^Z.card) => localEntry p Z M i j) i j]
  rfl

theorem local_lookup (p : ℕ) {L : Op (Λ.Basis Z)} (a b : Λ.Basis Z) :
    (record p Z (Λ.lift Z L)).entry d (address a) (address b) = sample p (L a b) := by
  rw [lookup,localEntry,config_address,config_address,Box.lift,submatrix_apply,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply,kroneckerMap_apply,Matrix.one_apply_eq,mul_one]

theorem input_error (p : ℕ) (z : ℂ) :
    ‖value (Shadow.read p (sample p z))-z‖ ≤ 2*Rates.tiny p := by
  have he (x : ℝ) := read_abs p x
  have hr (x : Gaussian) : (value x).re = (x.1:ℝ) := by simp [value]
  have hi (x : Gaussian) : (value x).im = (x.2:ℝ) := by simp [value]
  rw [two_mul]
  apply (Shadow.norm_entry _).trans
  simp only [Complex.sub_re,Complex.sub_im,hr,hi,Shadow.read,sample]
  exact add_le_add (he _) (he _)

def blockOf (Z : Λ.Region) (F : ℕ → ℕ → Gaussian) : Op (Λ.Basis Z) :=
  Matrix.of fun a b => value (F (address a) (address b))

def localRead (p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) :=
  blockOf Z (Table.read d p (record p Z M))

theorem block_error (p : ℕ) (Z : Λ.Region) (L : Op (Λ.Basis Z)) :
    ‖localRead p Z (Λ.lift Z L)-L‖ ≤ (d:ℝ)^Z.card*(2*Rates.tiny p) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Λ.basis_card Z : (Fintype.card (Λ.Basis Z):ℝ) ≤ (d:ℝ)^Z.card)
    (by have := Rates.tiny_pos p;positivity))
  refine Shadow.norm_from_entries _ (by have := Rates.tiny_pos p;positivity) ?_
  intro a b
  rw [Matrix.sub_apply,localRead,blockOf,Matrix.of_apply,Table.read,local_lookup]
  exact input_error _ _

theorem lifted_error (p : ℕ) (h : Λ.Supported Z M) :
    ‖Λ.lift Z (localRead p Z M)-M‖ ≤ (d:ℝ)^Z.card*(2*Rates.tiny p) := by
  obtain ⟨L,rfl⟩ := h
  let f := onFactor (Λ.split Z).symm
  change ‖f (localRead p Z (Λ.lift Z L)) - f L‖ ≤ _
  rw [← map_sub]
  exact (embed_norm f _).trans (block_error _ _ _)


end JointAreaLaws.Input
