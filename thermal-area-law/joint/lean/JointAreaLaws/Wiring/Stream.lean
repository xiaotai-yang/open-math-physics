import JointAreaLaws.Wiring.Labels

/-! A uniform pass producing every group record. Two copies of the dimension list are routed independently. One is for this group and the other for its successor. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

abbrev Record := ℕ × Labels × Labels × List Table

def key (j : Job M d R t) (a : Table) :=
  Packing.owner R (width j) j.n (rows j) a.1

def groupTables (j : Job M d R t) (a : Place j) :=
  (chunk j.toSource (width j) (rows j) a).map j.toSource.table

def data (j : Job M d R t) (a : Place j) : Record :=
  (a.val,labels j a,labels j (finRotate _ a),groupTables j a)

theorem tables_eq (j : Job M d R t) (a : Place j) :
    fiber (key j) j.chain.2.2 a.val = groupTables j a := by
  unfold fiber groupTables chunk
  change ((j.zs.map j.toSource.table).filter _) = _
  rw [List.filter_map];rfl

theorem tables_lt (j : Job M d R t) (hr : 0 < R) :
    ∀ x ∈ j.chain.2.2,key j x < rows j := by
  intro x hx
  obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hx
  exact (short j.toSource hZ).owner_lt (geometry j hr)

theorem group_size (j : Job M d R t) (a : Place j) (hr : 0 < R) :
    (groupTables j a).length ≤ 2*span R (width j)*many R := by
  rw [groupTables,List.length_map];exact chunk_max _ (geometry j hr) _

theorem items_size {A : Type} [Format A] {r : I → ℕ} {L : I → List A}
    (h : Items r L) (hl : Small r fun i => (L i).length) : Size r L := by
  obtain ⟨q,hq⟩ := h
  exact Size.of_list hl (show Small r (fun i => (r i+2)^q) from ⟨q,fun _ => le_rfl⟩)
    (fun _ => le_rfl) hq

namespace Setup
variable (h : Setup C T f)
include h
theorem tagged_input : Feed T fun i => tagged (f i) :=
  Feed.listed (n := fun i => (f i).n)
    (X := fun i s => (f i).Λ.spin ((f i).Λ.site s)+1)
    h.dims h.context h.n.size (fun i => tag (f i))
    (fun _ _ _ _ _ hk hσ => hk.pair hσ)

theorem send_tags (hr : 0 < R) :
    Routed T (fun i => rows (f i)) fun i a => bits (labels (f i) a) := by
  apply (h.tagged_input.eachList h.context (h.addresses hr)
    (fun i => dest (f i)) (fun _ => id) (fun i => tag_lt _ hr)
    (fun _ _ _ _ he hx _ => ((h.toBasics.lift he).row_at hx.fst).pair hx)).congr
  intro i a;rw [List.map_id];rfl

theorem send_targets (hr : 0 < R) :
    Routed T (fun i => rows (f i)) fun i a => bits (labels (f i) (finRotate _ a)) := by
  apply (h.tagged_input.eachList h.context (h.addresses hr)
    (fun i v => previous (rows (f i)) (dest (f i) v)) (fun _ => id)
    (fun _ _ _ => Nat.mod_lt _ (groups_pos _ _ _)) ?_).congr
  · intro i a;rw [List.map_id,previous_labels _ hr]
  intro _ _ _ _ he hx _
  have hv := h.toBasics.lift he
  exact ((((hv.row_at hx.fst).add hv.number).pred).mod hv.number).pair hx

theorem send_terms (hr : 0 < R) :
    Routed T (fun i => rows (f i)) fun i a => bits (groupTables (f i) a) := by
  apply (h.parts.eachList h.context (h.addresses hr)
    (fun i => key (f i)) (fun _ => id) (fun i => tables_lt _ hr)
    (fun _ _ _ _ he hx _ => ((h.toBasics.lift he).key hx.fst).pair hx)).congr
  intro i a;rw [List.map_id,tables_eq]

theorem send (hr : 0 < R) :
    Routed T (fun i => rows (f i)) fun i a => bits (data (f i) a) :=
  (Routed.tag h.context (h.addresses hr) (fun _ => bits)
    (fun _ _ _ _ _ hx => hx.raw)).append ((h.send_tags hr).append
      ((h.send_targets hr).append (h.send_terms hr)))

theorem read (hr : 0 < R) : Reads T fun i => List.ofFn (data (f i)) :=
  (h.send hr).array h.context (h.addresses hr) h.p h.p_small (fun _ => rows_le _)

theorem tag_size (hr : 0 < R) (g : J → I) (x : ∀ j,Place (f (g j))) :
    Size (fun j => C.r (g j)) (fun j => labels (f (g j)) (x j)) := by
  have hi := h.tagged_input.size
  rw [← h.context.size] at hi
  apply items_size ((hi.reindex g).of_mem (fun _ _ hx => (List.mem_filter.mp hx).1))
  exact ((h.size.trans (small_span f)).scale 2).reindex g |>.mono fun _ => label_size _ _ hr

theorem tables_size (hr : 0 < R) (g : J → I) (x : ∀ j,Place (f (g j))) :
    Size (fun j => C.r (g j)) (fun j => groupTables (f (g j)) (x j)) := by
  have hi := h.parts.size
  rw [← h.context.size] at hi
  apply items_size
  · apply (hi.reindex g).of_mem
    intro j _ hx;rw [← tables_eq] at hx;exact (List.mem_filter.mp hx).1
  exact ((((h.size.trans (small_span f)).scale 2).mul (Small.const _ (many R))).reindex g).mono
    fun _ => group_size _ _ hr

theorem space (hr : 0 < R) (g : J → I) (x : ∀ j,Place (f (g j))) :
    Size (fun j => C.r (g j)) (fun j => data (f (g j)) (x j)) :=
  ((h.number.size.reindex g).below (fun j => (x j).isLt.le)).prod
    ((h.tag_size hr g x).prod ((h.tag_size hr g (fun j => finRotate _ (x j))).prod (h.tables_size hr g x)))
end Setup


end JointAreaLaws.Wiring
