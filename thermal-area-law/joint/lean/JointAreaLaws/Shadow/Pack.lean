import JointAreaLaws.Shadow.Digits

/-! Keeping an encoded vector across an iteration. The exact vector is used only to prove accuracy. The machine reads integer pairs. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Numeric
variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X : I → Type} [∀ i,Fintype (X i)] {S : Shape G X}
    {a : ∀ i,X i → ℂ} {v : ∀ i,X i → Digit} {p s : I → ℕ}

def Close {X : Type} (p s : ℕ) (v : X → Digit) (a : X → ℂ) :=
  (s = 0 ∧ v = 0) ∨ ∀ x, ‖decoded p (v x)-a x‖ ≤ tiny s

namespace Close
variable {X : Type} {p m n : ℕ} {a : X → ℂ} {v : X → Digit}

theorem weaken (h : Close p n v a) (hm : m ≤ n) : Close p m v a := by
  rcases h with ⟨rfl,rfl⟩ | he
  · exact Or.inl ⟨by omega,rfl⟩
  exact Or.inr fun x => (he x).trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) hm))

theorem size (h : Close p n v a) {M : ℕ} (hb : ∀ x,‖a x‖ ≤ 2^M) (x : X) :
    (bits (v x)).length ≤ 4*(M+1+p)+8 := by
  apply decode_length
  rcases h with ⟨rfl,rfl⟩ | he
  · simp [decoded,read,value]
  have hm : tiny n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [pow_succ]
  linarith [(norm_sub_norm_le (decoded p (v x)) (a x)).trans (he x),hb x,
    one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := M)]

theorem weighted (h : Close p n v a) (x : X) :
    2^n * ‖decoded p (v x)-a x‖ ≤ 1+‖a x‖ := by
  rcases h with ⟨rfl,rfl⟩ | he
  · simp [decoded,read,value]
  exact ((mul_le_mul_of_nonneg_left (he x) (by positivity : (0:ℝ) ≤ 2^n)).trans_eq
    (by rw [tiny,mul_inv_cancel₀ (by positivity)])).trans (le_add_of_nonneg_right (norm_nonneg _))

end Close

def Light (G : Gauge I) (a : ∀ i,X i → ℂ) :=
  Moderate (fun j : Sigma X => G.w j.1) fun j => ‖a j.1 j.2‖

omit [∀ i,Fintype (X i)] in
theorem Light.pull (h : Light G a) (f : J → I) : Light (G.pull f) (fun j => a (f j)) :=
  Moderate.pull h (fun j : Σ j : J,X (f j) => ⟨f j.1,j.2⟩)

omit [(i : I) → Fintype (X i)] in
theorem Light.bound (h : Light G a) : ∃ k,∀ i x,‖a i x‖ ≤ 2^(G.limit k i) :=
  let ⟨k,hk⟩ := Moderate.limit h;⟨k,fun i x => hk ⟨i,x⟩⟩

theorem Light.size (h : Light G a) (S : Shape G X) (hp : Small G.C.r p)
    (he : ∀ i,Close (p i) (s i) (v i) (a i)) :
    Size G.C.r (fun i => table (S.e i) (v i)) := by
  obtain ⟨k,hk⟩ := h.bound
  have ht := (((((G.base (G.small k)).add_right 1).add hp).scale 4).add_right 8)
  refine Size.of_list S.width.size ht (fun i => List.length_ofFn.le) ?_
  intro i x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact (he i).size (hk i) _

theorem Light.values (h : Light G a) (hv : Held S p v)
    (he : ∀ i,Close (p i) (G.p i) (v i) (a i)) : Values S a :=
  hv.values h (((Moderate.const _ 1).add h).mono fun j => (he j.1).weighted j.2)

theorem Values.pack (h : Values S a) (hp : Calc G.C p) (hs : Small G.C.r p)
    (ht : ∀ i,G.p i ≤ p i) :
    ∃ (k : ℕ) (v : ∀ i,X i → Digit),
      (∀ i,Close (p i) (G.p i - G.limit k i) (v i) (a i)) ∧
      Soft G (fun i => table (S.e i) (v i)) := by
  obtain ⟨v,hv,he⟩ := h.store hp hs ht
  obtain ⟨k,hk⟩ := Moderate.limit he
  let y (i) := if G.high k i then v i else 0
  refine ⟨k,y,?_,k,(hv.1.restrict _).congr fun j => ?_⟩
  · intro i
    by_cases hi : G.high k i
    · unfold y;rw [if_pos hi]
      exact Or.inr fun x => (loss_iff hi).mp (hk ⟨i,x⟩)
    exact Or.inl ⟨Nat.sub_eq_zero_of_le (le_of_not_ge hi),if_neg hi⟩
  simp [y,j.property]

theorem Soft.use {A : Type} [Format A] {x : I → A} (h : Soft G x) :
    ∃ k : ℕ,∀ (J : Type) (D : Context J) (f : J → I),Extension G.C D f →
      (∀ j,G.high k (f j)) → Calc D (fun j => x (f j)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro J D f he hh
  have hu : Extension (G.above k).C D (fun j => ⟨f j,hh j⟩) := he
  exact hu.lift hk

theorem Light.recover (h : Light G a)
    (hv : Soft G (fun i => table (S.e i) (v i)))
    (hp : Calc G.C p) (hs : Small G.C.r p)
    (he : ∀ i,Close (p i) (s i) (v i) (a i))
    {m : I → ℕ} (hm : Small G.w m) (hl : ∀ i,G.p i ≤ s i+m i) : Values S a := by
  obtain ⟨k,hk⟩ := hv
  let z i := table (S.e i) (v i)
  have hr : Soft S.focus (fun j => read (p j.1) (v j.1 j.2)) := by
    obtain ⟨l,hh⟩ := Soft.use (G := G) (x := z) ⟨k,hk⟩
    let H := S.focus.above l
    have hu : Extension G.C H.C (fun j => j.val.1) := S.keep.restrict _
    have hg := hh _ _ _ hu (fun j => j.property)
    have ha := Calc.access (C := H.C) (X := fun j => X j.val.1) (e := fun j => S.e j.val.1) (F := fun j => v j.val.1) hg
    have hi := ha _ H.C id (fun j => j.val.2) (Extension.pull _ id) (S.key.restrict _)
    exact ⟨l,calc_read (hu.lift hp) (hu.small hs) hi⟩
  obtain ⟨l,hr⟩ := hr
  apply Near.of_high (G := S.focus) (k := l) h
  refine Near.of_compute hr (Moderate.pull h Subtype.val) ?_
  have hu := (Moderate.power (hm.reindex (@Sigma.fst I X))).mul
    ((Moderate.const _ 1).add h) (by intros;positivity)
  refine Moderate.mono (hu.pull (@Subtype.val _ (S.focus.high l))) fun j => ?_
  let i := j.val.1
  have hw := (he i).weighted j.val.2
  have hn := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((hl i).trans_eq (Nat.add_comm ..)))
    (norm_nonneg (decoded (p i) (v i j.val.2)-a i j.val.2))
  rw [pow_add,mul_assoc] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left hw (by positivity))


end JointAreaLaws.Shadow
