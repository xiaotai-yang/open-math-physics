import JointAreaLaws.Serialize.Tensor

/-! Looping over physical digits and both virtual indices in the exact order of the binary train format. The costs of producing individual Gaussian rational entries are included. -/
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
variable {Y : I → Type} [∀ i,Fintype (Y i)] {S : Shadow.Shape (Engine.zero U.setup.known) Y}
    {a : ∀ j,Place (f (g j))} {F : ∀ i,Chain (f i) (Y i)}
variable [∀ i,DecidableEq (Y i)] {q : J → ℚ} {s : ∀ j, Fin (f (g j)).n}
    {b c : J → ℕ} {r v : ∀ j,Bond (f (g j)) (Y (g j))}

theorem arrange {n : I → ℕ} (hn : Calc C n) (hs : Code.Small C.r n)
    (W : ∀ i,Fin (n i) → Word) (hw : Indexed C n W) :
    Calc C fun i => Bits.block (n i) (W i) :=
  (hn.tabulate hs W hw).flatten

theorem four {n m : I → ℕ} (hn : Calc C n) (hs : Code.Small C.r n)
    (hm : Calc C m) (ht : Code.Small C.r m)
    (P : ∀ i,Fin (n i) → Fin (n i) → Fin (m i) → Fin (m i) → Gaussian)
    (body : ∀ (J : Type) (D : Context J) (g : J → I)
      (x y : ∀ j,Fin (n (g j))) (u v : ∀ j,Fin (m (g j))),
      Extension C D g → Calc D (fun j => (x j).val) → Calc D (fun j => (y j).val) →
      Calc D (fun j => (u j).val) → Calc D (fun j => (v j).val) →
      Calc D fun j => P (g j) (x j) (y j) (u j) (v j)) :
    Calc C fun i => Bits.block (n i) fun x => Bits.block (n i) fun y =>
      Bits.block (m i) fun u => Bits.block (m i) fun v => gaussian (P i x y u v) := by
  apply arrange hn hs
  intro J₁ D₁ f₁ x h₁ hx
  apply arrange (h₁.lift hn) (h₁.small hs)
  intro J₂ D₂ f₂ y h₂ hy
  have ha := h₁.trans h₂
  apply arrange (ha.lift hm) (ha.small ht)
  intro J₃ D₃ f₃ u h₃ hu
  have hb := ha.trans h₃
  apply arrange (hb.lift hm) (hb.small ht)
  intro J₄ D₄ f₄ v h₄ hv
  have hc := hb.trans h₄
  have hd := body J₄ D₄ _ (fun j => x (f₂ (f₃ (f₄ j)))) (fun j => y (f₃ (f₄ j)))
    (fun j => u (f₄ j)) v hc ((h₂.trans (h₃.trans h₄)).lift hx)
    ((h₃.trans h₄).lift hy) (h₄.lift hu) hv
  exact hd.raw

variable [∀ i,Nonempty (Y i)] {z : I → ℚ}

def wordAt (j : Job M d R t) (P : Train j.Λ) (s : Fin j.n) :=
  Bits.block (j.Λ.spin (j.Λ.site s)+1) fun x =>
    Bits.block (j.Λ.spin (j.Λ.site s)+1) fun y =>
      Bits.block P.bond fun u => Bits.block P.bond fun v => gaussian (P.tensor s x y u v)

theorem word_code (H : Ribbon.Readable U S F) (h : Position U D g a s)
    (hz : Calc D fun j => z (g j)) :
    Calc D fun j => wordAt (f (g j)) (make U S F z (g j)) (s j) := by
  have hs : Code.Small D.r fun j => (f (g j)).Λ.spin ((f (g j)).Λ.site (s j))+1 :=
    (Code.Small.const _ d).mono fun j => (f (g j)).Λ.bound _
  have hm := h.ext.lift (count (U := U) (S := S) (F := F) (z := z))
  have ht := h.ext.small (size (U := U) (S := S) (F := F) (z := z))
  apply four h.dim hs hm ht (fun j => (make U S F z (g j)).tensor (s j))
  intro K E p x y u v he hx hy hu hv
  exact read (z := z) H (h.lift he) (he.lift hz)
    (x := x) (y := y) (u := u) (v := v) hx hy hu hv

def groupWord (j : Job M d R t) (P : Train j.Λ) (a : Place j) :=
  (interval j (wordAt j P) a).flatten

theorem group_code (H : Ribbon.Readable U S F) (h : Ribbon.Edge U D g a)
    (hz : Calc D fun j => z (g j)) :
    Calc D fun j => groupWord (f (g j)) (make U S F z (g j)) (a j) := by
  have ht := h.record.here
  apply arrange (length_code ht) (length_small ht)
    (fun j i => wordAt (f (g j)) (make U S F z (g j)) (location (f (g j)) (a j) i))
  intro K E p i he hi
  have hs : Position U E (fun j => g (p j)) (fun j => a (p j))
      (fun j => location (f (g (p j))) (a (p j)) (i j)) :=
    ⟨h.lift he,(he.lift (start_code ht)).add hi,fun _ => group_location _ _ _ _⟩
  exact word_code (z := z) H hs (he.lift hz)

theorem bits_eq (j : Job M d R t) (hr : 0 < R) (P : Train j.Λ) :
    P.bits = nat P.bond ++ (List.ofFn (groupWord j P)).flatten := by
  change nat P.bond ++ (List.ofFn (wordAt j P)).flatten = _
  rw [← intervals j hr (wordAt j P),List.flatten_flatten,List.map_ofFn];rfl


end JointAreaLaws.Serialize
