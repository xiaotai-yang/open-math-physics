import JointAreaLaws.Fold.Length

/-! Uniform sizes of all prefix and suffix workspaces. The value of the interval length may be exponential in the local input size. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I H A : Type} [Format A] {X J : I → Type} [∀ i,Fintype (J i)]
    {C : Context I} {D : Context H} {f : H → I}
    {a : ∀ i,X i → A} {e : ∀ i,Code.Order (J i)} {p r n : I → ℕ}
    {W : ∀ i,X i → X i → Block (J i)}

def Short (r : I → ℕ) (a : ∀ i,X i → A) :=
  Size (fun j : Sigma X => r j.1) (fun j => a j.1 j.2)

theorem Short.bound (h : Short r a) : ∃ k,∀ i x,(bits (a i x)).length ≤ (r i+2)^k :=
  let ⟨k,hk⟩ := h;⟨k,fun i x => hk ⟨i,x⟩⟩

theorem Short.size (h : Short r a) (f : H → I) (x : ∀ j,X (f j)) :
    Size (fun j => r (f j)) (fun j => a (f j) (x j)) :=
  let ⟨k,hk⟩ := h.bound;⟨k,fun _ => hk _ _⟩

theorem Short.reindex (h : Short r a) (f : H → I) :
    Short (fun j => r (f j)) (fun j => a (f j)) :=
  let ⟨k,hk⟩ := h.bound;⟨k,fun _ => hk _ _⟩

structure Caps (r : I → ℕ) (a : ∀ i,X i → A) (p : I → ℕ)
    (W : ∀ i,X i → X i → Block (J i)) : Prop where
  short : Short r a
  card : Small r fun i => Fintype.card (J i)
  bound : ∃ K : I → ℕ,Small r K ∧ ∀ i,p i ≤ K i ∧ ∀ x y,Safe (K i) (2^(K i)) (W i x y)

theorem Routine.caps (h : Routine C a e p W) (ha : Short C.r a) (hp : Small C.r p) :
    Caps C.r a p W := by
  let V : Engine.Arguments C X A := ⟨a,ha⟩
  let R := V.prod V
  have hw := h.link (Σ i,X i × X i) R.ctx Sigma.fst (fun j => j.2.1) (fun j => j.2.2) R.outer R.arg.fst R.arg.snd
  obtain ⟨k,hk⟩ := Calc.size hw
  let b i := (C.r i+2)^k
  have hb : Small C.r b := ⟨k,fun _ => le_rfl⟩
  refine ⟨ha,h.hw.size,_,hp.add hb,fun i => ⟨Nat.le_add_right _ _,?_⟩⟩
  intro x y
  exact safe_of_length (e := e i) ((hk ⟨i,x,y⟩).trans (Nat.le_add_left _ _))

theorem Caps.reindex (h : Caps r a p W) (f : H → I) :
    Caps (fun j => r (f j)) (fun j => a (f j)) (fun j => p (f j)) (fun j => W (f j)) := by
  obtain ⟨K,hk,hb⟩ := h.bound
  exact ⟨h.short.reindex f,h.card.reindex f,_,hk.reindex f,fun _ => hb _⟩

theorem small_space {c m q : I → ℕ} (hc : Small r c) (hm : Small r m) (hq : Size r q) :
    Small r fun i => space (c i) (m i) (q i) :=
  ((hq.nat.scale 2).add_right 2).add ((hc.mul ((hc.mul ((hm.scale 4).add_right 17)).add_right 2)).add_right 1)

theorem stored_length {J X : Type} [Fintype J] [Nonempty J] {p m q n k : ℕ}
    {W : X → X → Block J} {u : Summary X J} {l : List X} (a : X → A) (e : Code.Order J)
    (ha : ∀ x,(bits (a x)).length ≤ k)
    (h : correct W p l u) (hp : p ≤ m) (hw : ∀ x y,Safe m q (W x y)) (hl : l.length ≤ n) :
    (bits (u.map (data (fun _ : Unit => a) (fun _ => e) ()))).length ≤
      2*k+space (Fintype.card J) m (n*(q+Block.stepBits J m))+4 := by
  rcases u with _|⟨x,y,v⟩
  · change 1 ≤ _;omega
  obtain ⟨_,_,hv⟩ := h
  have he (b) (hb : b ∈ v) := hv.bounded hp (q := q) (fun t ht => by
    obtain ⟨x,_,y,_,rfl⟩ := links_mem ht
    exact hw _ _) b hb
  have ht : (bits (v.map (Code.pack e))).length ≤
      space (Fintype.card J) m (n*(q+Block.stepBits J m))+2 := by
    cases v with
    | none => change 1 ≤ _;omega
    | some b =>
      have hu : (links W l).length ≤ n := (links_length _ _).le.trans ((Nat.sub_le _ _).trans hl)
      have hf := ((he b rfl).small (Nat.mul_le_mul_right _ hu)).length e
      change (bits [Code.pack e b]).length ≤ _
      simp;omega
  change (bits [(a x,a y,v.map (Code.pack e))]).length ≤ _
  simp only [bit_cons,List.length_append,List.length_cons,bit_pair,bit_nil,List.length_nil]
  have := ha x;have := ha y;omega

theorem Caps.summary [∀ i,Nonempty (J i)] (h : Caps r a p W)
    {u : ∀ i,Summary (X i) (J i)} {l : ∀ i,List (X i)}
    (e : ∀ i,Code.Order (J i)) (hn : Size r n)
    (hu : ∀ i,correct (W i) (p i) (l i) (u i)) (hl : ∀ i,(l i).length ≤ n i) :
    Size r fun i => store a e i (u i) := by
  obtain ⟨m,hm,hb⟩ := h.bound
  obtain ⟨k,hk⟩ := h.short.bound
  have h₀ : Size r (fun i => 2^m i) := (Size.const r 2).pow hm
  have hs : Small r fun i => Block.stepBits (J i) (m i) :=
    (((h.card.add_right 4).add hm).add hm)
  have hr := small_space h.card hm (hn.mul (h₀.add hs.encoded))
  have ht : Small r (fun i => (r i+2)^k) := ⟨k,fun _ => le_rfl⟩
  exact (((ht.scale 2).add hr).add_right 4).mono fun i =>
    stored_length (a i) (e i) (hk i) (hu i) (hb i).1 (hb i).2 (hl i)


end JointAreaLaws.Fold
