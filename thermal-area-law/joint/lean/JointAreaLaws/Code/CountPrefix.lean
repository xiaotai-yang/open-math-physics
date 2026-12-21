import JointAreaLaws.Code.Stream

/-! Reading raw concatenations prefixed by a binary count. Each field decoder can be a different subroutine from the scanner of the output format. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A : Type} [Format A] {r n : I → ℕ} {x : I → ℕ} {y : I → A}
    {L : I → List A} {g : A → Word} {X Y Z U : I → Word}

def counted (g : A → Word) (l : List A) := bits l.length ++ l.flatMap g

theorem Writes.before (h : Writes r Y Z U) (g : Executes r X Y) : Writes r X Z U := by
  obtain ⟨P,t,ht,hp⟩ := h
  obtain ⟨Q,s,hs,hq⟩ := g
  exact ⟨Q ;;ₛ P,_,hs.add ht,fun i a b c d => (hq i a b c d).seq (hp i a _ _ _)⟩

theorem Executes.marked (hs : Size r x) :
    Executes r (fun i => bits (x i)) (fun i => decide (x i ≠ 0) :: bits (x i)) :=
  (Calc.input hs).nonzero.pair (Calc.input hs)

theorem Writes.readOne (hs : Size r x) (hy : Size r y)
    (h : Executes r (fun i => g (y i)) (fun i => bits (y i))) :
    Writes r (fun i => bits (x i) ++ g (y i))
      (fun i => decide (x i - 1 ≠ 0) :: bits (x i-1)) (fun i => true :: bits (y i)) := by
  have hi := hs.prod hy
  have hc := (Calc.input hi).snd.raw
  have hd := (Calc.input hi).fst.pred
  exact (Writes.of_exec (U := fun i => true :: bits (y i))
    (Y := fun i => decide (x i - 1 ≠ 0) :: bits (x i-1))
    (((Calc.const _ true).cons hc).pair (hd.nonzero.pair hd)) hi).before
      (h.under (scanner x) hs)

theorem Pass.counted (hl : Linear r n fun i => (L i).length)
    (hs : Size r fun i => (L i).length) (hi : Items r L) (g : A → Word)
    (h : ∀ (J : Type) (f : J → I) (x : J → A), (∀ j,x j ∈ L (f j)) →
      Executes (fun j => r (f j)) (fun j => g (x j)) (fun j => bits (x j))) :
    Pass r n (fun i => Code.counted g (L i)) (fun i => bits (L i)) := by
  let m i := (L i).length
  let S (i : I) (k : ℕ) := bits (m i-k) ++ ((L i).drop k).flatMap g
  let U (i : I) := byIndex (L i) (fun _ x => true :: bits x)
  have hw : Streams r n (fun i => token 0 (m i) :: S i 0) (fun i => S i (m i))
      (fun i => (List.range (m i)).flatMap (U i)) := by
    apply Streams.loop (S := S) (U := U) hl
    let J := Tick m
    let f (j : J) := j.1
    let y (j : J) := (L (f j)).get j.2
    let k (j : J) := j.2.val
    have hy (j : J) : y j ∈ L (f j) := List.get_mem _ _
    have hn : Size (fun j => r (f j)) (fun j => m (f j)-k j) :=
      (hs.reindex f).below fun _ => Nat.sub_le _ _
    have hq := (Writes.readOne hn ((hi.reindex f).size hy) (h J f y hy)).suffix
      (fun j => ((L (f j)).drop (k j+1)).flatMap g)
    have ex : (fun j : J => S j.1 j.2.val) =
        (fun j => (bits (m (f j)-k j) ++ g (y j)) ++ ((L (f j)).drop (k j+1)).flatMap g) := by
      funext j
      unfold S
      have hj : j.2.val < (L j.1).length := j.2.isLt
      rw [List.drop_eq_getElem_cons hj,List.flatMap_cons,List.append_assoc]
      rfl
    have ey : (fun j : J => token (j.2.val+1) (m j.1) :: S j.1 (j.2.val+1)) =
        (fun j => (decide (m (f j)-k j-1 ≠ 0) :: bits (m (f j)-k j-1)) ++
          ((L (f j)).drop (k j+1)).flatMap g) := by
      funext j
      have eq : (j.2.val+1 < m j.1) = (m j.1-j.2.val-1 ≠ 0) := by apply propext;omega
      unfold S
      simp only [f,k,token,eq,← Nat.sub_sub,List.cons_append]
    have eu : (fun j : J => U j.1 j.2.val) = (fun j => true :: bits (y j)) := by
      funext j
      have hj : j.2.val < (L j.1).length := j.2.isLt
      simp [U,byIndex,hj,y,f]
    erw [ex,ey,eu]
    exact hq
  have ev : (fun i => token 0 (m i) :: S i 0) =
      (fun i => (decide (m i ≠ 0) :: bits (m i)) ++ (L i).flatMap g) := by
    funext i;simp [token,S,Nat.pos_iff_ne_zero]
  have et : (fun i => S i (m i)) = (fun _ => bits (0:ℕ)) := by
    funext i;simp [S,m]
  have eu : (fun i => (List.range (m i)).flatMap (U i)) = (fun i => pieces (L i)) := by
    funext i;exact range_flat _ _
  rw [ev,et,eu] at hw
  have hg := (hw.before ((Executes.marked hs).suffix (fun i => (L i).flatMap g))).collect
  have ez : (fun i => pieces (L i) ++ bits (0:ℕ)) = (fun i => bits (L i)) := by
    funext i;rw [pieces_bits];rfl
  rw [ez] at hg;exact hg

theorem Pass.short (h : Pass r n X Y) (hs : Small r n) :
    Executes r X Y := by
  obtain ⟨P,t,⟨k,hk⟩,hp⟩ := h
  have hb : Small r (fun i => (r i+2)^k) := ⟨k,fun _ => le_rfl⟩
  exact ⟨P,t,((hs.add_right 1).mul hb).mono hk,hp⟩

theorem Pass.fields (hl : Linear r n fun i => (L i).length)
    (hs : Size r fun i => (L i).length) (hi : Items r L) :
    Pass r n (fun i => Code.counted bits (L i)) (fun i => bits (L i)) :=
  Pass.counted hl hs hi _ fun _ _ _ _ => Executes.refl _ _

theorem Executes.fields (hs : Small r fun i => (L i).length) (hi : Items r L) :
    Executes r (fun i => Code.counted bits (L i)) (fun i => bits (L i)) :=
  (Pass.fields (Linear.bound _ _) hs.encoded hi).short hs


end JointAreaLaws.Code
