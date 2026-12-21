import JointAreaLaws.Code.Feed

/-! Routing variable-length word fragments by their integer destinations. The output is formed by stable radix passes, followed by a single scan that removes the addresses. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A : Type} [Format A] {C : Context I} {T : Tape I}
    {m n p : I → ℕ} {X : ∀ i,Fin (n i) → A}

theorem range_prefix {k l : ℕ} (h : k ≤ l) :
    (List.range l).filter (fun j => decide (j < k)) = List.range k := by
  induction l, h using Nat.le_induction with
  | base =>
    apply List.filter_eq_self.mpr
    exact fun _ he => decide_eq_true (List.mem_range.mp he)
  | succ l hl ih => rw [List.range_succ,List.filter_append,ih];simp [Nat.not_lt.mpr hl]

theorem indices_eq (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem <;> simp

theorem Feed.indices (h : Feed T (fun i => List.ofFn (X i))) (hc : Supply C T)
    (hn : Size C.r n) (hm : Calc C m) (hle : ∀ i,m i ≤ n i) :
    Feed T fun i => List.range (m i) := by
  have hg := (h.listed hc hn (fun _ k => k.val) (fun _ _ _ _ _ hk _ => hk)).congr
    fun i => indices_eq _
  exact (hg.filter hc (fun i j => decide (j < m i))
    fun _ _ _ _ he hx _ => hx.lt (he.lift hm)).congr fun i => range_prefix (hle i)

abbrev Packet := ℕ × Word
def receive (L : List Packet) (j : ℕ) := (fiber Prod.fst L j).flatMap Prod.snd
def Routed (T : Tape I) (m : I → ℕ) (F : ∀ i,Fin (m i) → Word) :=
  ∃ L : I → List Packet, Feed T L ∧ (∀ i,∀ a ∈ L i,a.1 < m i) ∧
    ∀ i (j : Fin (m i)),receive (L i) j.val = F i j

theorem receive_append (L K : List Packet) (j : ℕ) :
    receive (L++K) j = receive L j ++ receive K j := by
  simp [receive,fiber]

theorem receive_map {B : Type} (L : List B) (G : B → ℕ) (F : B → Word) (j : ℕ) :
    receive (L.map fun b => (G b,F b)) j = (fiber G L j).flatMap F := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    by_cases h : G b = j <;> simp [receive,fiber,h] at ih ⊢ <;> simp [ih]

theorem receive_tag (F : ℕ → Word) (n : ℕ) (i : Fin n) :
    receive ((List.range n).map fun j => (j,F j)) i.val = F i.val := by
  rw [receive_map]
  have he : fiber id (List.range n) i.val = [i.val] := by
    have hh := List.nodup_range (n := n)
    have hd : (fiber id (List.range n) i.val).Nodup := hh.filter _
    have hm : ∀ x,x ∈ fiber id (List.range n) i.val ↔ x = i.val := by
      intro x
      simp only [fiber,List.mem_filter,id_eq,decide_eq_true_eq,List.mem_range]
      exact and_iff_right_of_imp fun he => he ▸ i.isLt
    generalize fiber id (List.range n) i.val = xs at hd hm ⊢
    cases xs with
    | nil => exact False.elim (List.not_mem_nil ((hm _).mpr rfl))
    | cons a xs =>
      have ha := (hm a).mp (List.mem_cons_self ..)
      have hx : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb =>
        (List.nodup_cons.mp hd).1 (by
          have := (hm b).mp (List.mem_cons_of_mem _ hb)
          rwa [ha,← this])
      rw [ha,hx]
  change (fiber id (List.range n) i.val).flatMap F = _
  rw [he,List.flatMap_singleton]

namespace Routed
variable {F G : ∀ i,Fin (m i) → Word}

theorem congr (h : Routed T m F) (he : ∀ i j,F i j = G i j) : Routed T m G :=
  (show F = G from funext fun i => funext (he i)) ▸ h

theorem append (h : Routed T m F) (g : Routed T m G) :
    Routed T m fun i j => F i j ++ G i j := by
  obtain ⟨a,ha,ea,ua⟩ := h
  obtain ⟨b,hb,eb,ub⟩ := g
  refine ⟨_,ha.append hb,?_,fun i j => by rw [receive_append,ua,ub]⟩
  intro i p hp
  exact (List.mem_append.mp hp).elim (ea i p) (eb i p)

theorem tag (hc : Supply C T) (hr : Feed T fun i => List.range (m i))
    (F : I → ℕ → Word)
    (body : ∀ (J : Type) (D : Context J) (f : J → I) (x : J → ℕ),
      Extension C D f → Calc D x → Calc D fun j => F (f j) (x j)) :
    Routed T m (fun i j => F i j.val) := by
  refine ⟨_,hr.map hc (fun i x => (x,F i x))
    (fun _ _ _ _ he hx _ => hx.pair (body _ _ _ _ he hx)),?_,fun i j => receive_tag _ _ _⟩
  intro i a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  exact List.mem_range.mp hj

theorem constant (hc : Supply C T) (hr : Feed T fun i => List.range (m i)) (w : Word) :
    Routed T m (fun _ _ => w) := tag hc hr (fun _ _ => w) fun _ _ _ _ _ _ => Calc.const _ w

end Routed


end JointAreaLaws.Code
