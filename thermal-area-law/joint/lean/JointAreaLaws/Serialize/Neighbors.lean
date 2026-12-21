import JointAreaLaws.Wiring.Run
import JointAreaLaws.Unroll.Train
import JointAreaLaws.Ribbon.Decorate

/-! Obtaining two adjacent records in one pass after stable routing. The successor convention is cyclic and works at length one. -/
noncomputable section
namespace JointAreaLaws.Serialize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap Ribbon Unroll
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

variable {A : Type} [Format A]

def tag {m : ℕ} (F : Fin m → A) := List.ofFn fun i => (i.val,F i)

omit [Format A] in
theorem singleton {m : ℕ} (F : Fin m → A) (u : ℕ → ℕ) (b : ℕ) (x : Fin m)
    (he : ∀ i : Fin m,u i.val = b ↔ i = x) :
    fiber (fun a => u a.1) (tag F) b = [(x.val,F x)] := by
  have hn : (tag F).Nodup :=
    List.nodup_ofFn.mpr fun _ _ hh => Fin.ext (congrArg Prod.fst hh)
  have hd : (fiber (fun a => u a.1) (tag F) b).Nodup := hn.filter _
  have hh : ∀ a, a ∈ fiber (fun a => u a.1) (tag F) b ↔ a=(x.val,F x) := by
    intro a
    rw [fiber,List.mem_filter,decide_eq_true_eq,tag,List.mem_ofFn]
    constructor
    · rintro ⟨⟨i,rfl⟩,hv⟩;rw [(he i).mp hv]
    rintro rfl;exact ⟨⟨x,rfl⟩,(he x).mpr rfl⟩
  generalize fiber (fun a => u a.1) (tag F) b = l at hh hd ⊢
  cases l with
  | nil => exact False.elim (List.not_mem_nil ((hh _).mpr rfl))
  | cons a l =>
    have ha := (hh a).mp (List.mem_cons_self ..)
    have hl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw =>
      (List.nodup_cons.mp hd).1 (by
        have hv := (hh w).mp (List.mem_cons_of_mem _ hw)
        rwa [ha,← hv])
    rw [ha,hl]

theorem paired (h : Setup C T f) (hr : 0 < R)
    (L : ∀ i,Place (f i) → A) (hl : Feed T fun i => List.ofFn (L i)) :
    Feed T fun i => List.ofFn fun j => (L i j,L i (finRotate _ j)) := by
  have ht : Feed T (fun i => tag (L i)) :=
    hl.listed h.context h.number.size (fun i j => (j.val,L i j))
      fun _ _ _ _ _ hk hx => hk.pair hx
  have hb {i : I} {a : ℕ × A} (ha : a ∈ tag (L i)) : a.1 < rows (f i) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha;exact j.isLt
  have h₁ : Routed T (fun i => rows (f i)) (fun i j => bits (L i j)) := by
    apply (ht.distribute h.context (fun _ => Prod.fst) (fun _ a => bits a.2)
      (fun _ _ ha => hb ha) (fun _ _ _ _ _ hx _ => hx.fst.pair hx.snd.raw)).congr
    intro i j
    have he := singleton (L i) id j j (fun _ => Fin.ext_iff.symm)
    rw [show fiber Prod.fst (tag (L i)) j.val = _ from he,List.flatMap_singleton]
  have h₂ : Routed T (fun i => rows (f i)) (fun i j => bits (L i (finRotate _ j))) := by
    apply (ht.distribute h.context (fun i a => previous (rows (f i)) a.1)
      (fun _ a => bits a.2) (fun _ _ _ => Nat.mod_lt _ (groups_pos _ _ _))
      (fun _ _ _ _ he hx _ =>
        ((hx.fst.add (he.lift h.number)).pred.mod (he.lift h.number)).pair hx.snd.raw)).congr
    intro i j
    rw [singleton (L i) (previous _) _ (finRotate _ j)
      (fun a => (previous_eq a j).trans Fin.ext_iff.symm),List.flatMap_singleton]
  refine ⟨(h₁.append h₂).array (V := fun i j => (L i j,L i (finRotate _ j)))
    h.context (h.addresses hr) h.p h.p_small (fun _ => rows_le _),?_⟩
  apply Items.ofFn
  let g := @Sigma.fst I (fun i => Place (f i))
  exact ((hl.size.reindex g).size (fun j => List.mem_ofFn.mpr ⟨j.2,rfl⟩)).prod
    ((hl.size.reindex g).size (fun j => List.mem_ofFn.mpr ⟨finRotate _ j.2,rfl⟩))

def inputs (U : Device C T f X B) (i : I) (a : Place (f i)) :=
  U.call.data i (U.input i a)

def pair (U : Device C T f X B) (i : I) (a : Place (f i)) :=
  (inputs U i a,inputs U i (finRotate _ a))

omit [(i : I) → DecidableEq (K i)] in
theorem feed (H : U.Ready soft V seed) : Feed T fun i => List.ofFn (pair U i) := by
  apply paired U.setup U.ok.radius (inputs U)
  refine ⟨H.line.letters,?_⟩
  rw [← U.setup.context.size]
  exact Items.ofFn (U.call.size.reindex fun j : Σ i,Place (f i) => ⟨j.1,U.input j.1 j.2⟩)


end JointAreaLaws.Serialize
