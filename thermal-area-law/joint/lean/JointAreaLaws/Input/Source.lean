import JointAreaLaws.Input.Table
import JointAreaLaws.LocalTerms

/-! Exact correspondence between raw site records and the simulation's bit convention. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d R k : ℕ} {Λ : Box 1 d} {Z : Λ.Region} {p : ℕ} {X : Op Λ.Config}

def pos (x : Λ.Point) := (x 0).val
def sites (Z : Λ.Region) := (Z.image pos).sort (· ≤ ·)
def dimensions (Λ : Box 1 d) := List.ofFn fun i : Fin Λ.length => Λ.spin (Λ.site i)+1
def digit (p : ℕ) (z : ℝ) : ℤ := ⌊z * 2^p⌋
def sample (p : ℕ) (z : ℂ) : Entry := (digit p z.re,digit p z.im)
def localEntry (p : ℕ) (Z : Λ.Region) (X : Op Λ.Config) (i j : ℕ) :=
  sample p (X (Λ.configAt Z i) (Λ.configAt Z j))
def record (p : ℕ) (Z : Λ.Region) (X : Op Λ.Config) : Table :=
  (sites Z,(List.ofFn fun i : Fin (d^Z.card) =>
    List.ofFn fun j : Fin (d^Z.card) => localEntry p Z X i j).flatten)

theorem pos_injective (Λ : Box 1 d) : Function.Injective (pos (Λ := Λ)) := by
  intro x y h;funext i;rw [Subsingleton.elim i 0];exact Fin.ext h

@[simp] theorem site_pos (i : Fin Λ.length) : pos (Λ.site i) = i.val := rfl
@[simp] theorem sites_length (Z : Λ.Region) : (sites Z).length = Z.card := by
  rw [sites,length_sort,card_image_of_injective _ (pos_injective Λ)]

@[simp] theorem dimensions_length (Λ : Box 1 d) : (dimensions Λ).length = Λ.length :=
  List.length_ofFn

theorem mem_sites {n : ℕ} : n ∈ sites Z ↔ ∃ x ∈ Z,pos x = n := by simp [sites]

theorem record_complete (p : ℕ) (Z : Λ.Region) (X : Op Λ.Config) :
    Table.complete d (record p Z X) := by
  simp only [Table.complete,record,sites_length,List.length_flatten,List.map_ofFn,Function.comp_def,
    List.length_ofFn,List.ofFn_const,List.sum_replicate,smul_eq_mul,sq]

theorem wire_record (p : ℕ) (Z : Λ.Region) (X : Op Λ.Config) :
    Table.wire (record p Z X) = Λ.localBits p Z X := by
  simp only [Table.wire,record,counted,sites_length,List.flatMap_def,List.map_flatten,
    List.map_ofFn,Function.comp_def,List.flatten_flatten,Box.localBits,block]
  rfl

theorem wire_dimensions (Λ : Box 1 d) : counted bits (dimensions Λ) = Λ.shapeBits := by
  rw [counted,dimensions_length,dimensions,List.flatMap_def,List.map_ofFn]
  rfl

structure Source (d R : ℕ) where
  Λ : Box 1 d
  b : ℝ
  positive : 0 < b
  H : Λ.Local R b
  empty : H.term ∅ = 0
  zs : List Λ.Region
  once : zs.Nodup
  present : ∀ Z, Z ∈ zs ↔ H.term Z ≠ 0
  p : ℕ
  q : ℕ
  accuracy : q ≤ p
  length_le : Λ.length < 2^p
  energy_le : b ≤ 2^p

structure Observable (Λ : Box 1 d) (k : ℕ) where
  V : Op Λ.Config
  bound : ‖V‖ ≤ 1
  support : Λ.Region
  limited : support.card ≤ k
  localOp : Λ.Supported support V

structure Experiment (d R k : ℕ) extends Source d R where
  s : ℝ
  time_le : |b*s| ≤ 2^p
  left : Observable Λ k
  right : Observable Λ k

def Observable.table (O : Observable Λ k) (p : ℕ) := record p O.support O.V
def Source.term (S : Source d R) (Z : S.Λ.Region) := (S.b:ℂ)⁻¹ • S.H.term Z
def Source.table (S : Source d R) (Z : S.Λ.Region) := record S.p Z (S.term Z)
def Source.chain (S : Source d R) : Chain :=
  (dimensions S.Λ,(S.p,S.q,digit S.p S.b),S.zs.map S.table)
def Experiment.run (S : Experiment d R k) : Run :=
  (S.toSource.chain,digit S.p (S.b*S.s),S.left.table S.p,S.right.table S.p)

theorem Source.wire (S : Source d R) :
    Chain.wire S.chain = S.Λ.shapeBits ++ nat S.p ++ nat S.q ++ fixed S.p S.b ++ nat S.zs.length ++
      S.zs.flatMap (fun Z => S.Λ.localBits S.p Z (S.term Z)) := by
  simp only [chain,Chain.wire,wire_dimensions]
  simp only [bit_pair,counted,List.length_map,List.flatMap_map,
    table,wire_record,List.append_assoc]
  rfl

theorem Source.input (S : Source d R) : S.H.Input S.p S.q (Chain.wire S.chain) :=
  ⟨S.empty,S.zs,S.once,S.present,S.wire⟩

theorem Experiment.wire (S : Experiment d R k) :
    Run.wire S.run = Chain.wire S.toSource.chain ++ fixed S.p (S.b*S.s) ++
      S.Λ.localBits S.p S.left.support S.left.V ++ S.Λ.localBits S.p S.right.support S.right.V := by
  simp only [run,Run.wire,Observable.table,wire_record,List.append_assoc];rfl

theorem Source.norm (S : Source d R) (Z : S.Λ.Region) : ‖S.term Z‖ ≤ 1 := by
  obtain hz | ⟨x,hx⟩ := Z.eq_empty_or_nonempty
  · simp [term,hz,S.empty]
  have he := (single_le_sum (f := fun Z => ‖S.H.term Z‖) (fun _ _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ Z,hx⟩)).trans (S.H.strength x)
  rw [term,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg S.positive.le,
    inv_mul_le_iff₀ S.positive,mul_one]
  exact he

theorem Source.count (S : Source d R) : S.zs.length ≤ S.Λ.length * 2^(2*R+1) := by
  let T (x : S.Λ.Point) := (S.Λ.ball x R).powerset
  have he : S.zs.toFinset ⊆ univ.biUnion T := by
    intro Z hz
    have hv := (S.present Z).mp (List.mem_toFinset.mp hz)
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show Z ≠ ∅ by rintro rfl;exact hv S.empty)
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_powerset.mpr fun y hy =>
      mem_filter.mpr ⟨mem_univ _,S.H.range Z hv x hx y hy⟩⟩
  rw [← List.toFinset_card_of_nodup S.once]
  apply (card_le_card he).trans
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2^(2*R+1)) ?_).trans ?_)
  · intro x _
    rw [show T x = (S.Λ.ball x R).powerset from rfl,card_powerset]
    exact Nat.pow_le_pow_right (by omega) (by simpa using S.Λ.ball_card x R)
  rw [sum_const,smul_eq_mul,card_univ]
  have hh : Fintype.card S.Λ.Point ≤ S.Λ.length := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun x : S.Λ.Point => (x 0 : Fin S.Λ.length))
      (fun _ _ h => pos_injective S.Λ (congrArg Fin.val h))
  exact Nat.mul_le_mul_right _ hh


end JointAreaLaws.Input
