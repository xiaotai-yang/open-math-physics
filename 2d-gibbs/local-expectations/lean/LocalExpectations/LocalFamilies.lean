import GibbsDepth.FlowProducts
import GibbsDepth.GateCalculus
import LocalExpectations.DigitEvolution
import LocalExpectations.DysonWords

/-!
# Local families of operators and conjugation by local gates

* `LocalFam 𝒳 S β f`: the operators `f x` act on the set `S`, they depend only on the input bits at `S`, and
  `β` bounds their digit norm. Sums, products and propagators of local families are local families.
* `Letter.ofLocal`, `Words.ofLocal`: a local family whose norms are at most `c` is `c` times a letter.
* `LocalGates`: invertible local families with their inverses. `LocalGates.exists_conj_letter`: the
  conjugation with an ordered product of such gates maps a letter to a multiple of a letter. Only the gates
  that are reached from the patch of the letter matter, and which ones they are does not depend on the
  input.
* `NearWords.conj_gates`: the same for word sums. Every letter costs a factor `Γ`, which bounds the product
  of the norms of the gates that are reached.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

section Families

/-! ### Local families of operators -/

section LocalFam
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {𝒳 : Bits L} {S S' : Finset (Site L)} {β β' : ℝ}
  {f g : 𝒳.Cfg → Op (Site L) q}

theorem spinsAt_id (S : Finset (Site L)) : spinsAt (id : Site L → Site L) S = S := by
  ext; simp [mem_spinsAt]

/-- **A local family**: the operators act on `S`, they depend only on the bits at `S`, and `β` bounds their
digit norm, hence also their norm. -/
structure LocalFam (𝒳 : Bits L) (S : Finset (Site L)) (β : ℝ) (f : 𝒳.Cfg → Op (Site L) q) : Prop where
  supp : ∀ x, SupportedOn S (f x)
  loc : ∀ x x', 𝒳.AgreeOn S x x' → f x = f x'
  digits : ∀ u, digitNorm 𝒳.R (fun y => f (u, y)) ≤ β

namespace LocalFam

theorem nonneg (h : LocalFam 𝒳 S β f) : 0 ≤ β :=
  (digitNorm_nonneg 𝒳.one_le_R).trans (h.digits fun _ => false)

theorem norm_le (h : LocalFam 𝒳 S β f) (x : 𝒳.Cfg) : ‖f x‖ ≤ β :=
  (norm_le_digitNorm 𝒳.one_le_R (fun y => f (x.1, y)) x.2).trans (h.digits x.1)

theorem mono (h : LocalFam 𝒳 S β f) (hS : S ⊆ S') (hβ : β ≤ β') : LocalFam 𝒳 S' β' f :=
  ⟨fun x => (h.supp x).mono hS, fun x x' hx => h.loc x x' (hx.mono hS), fun u => (h.digits u).trans hβ⟩

theorem congr (h : LocalFam 𝒳 S β f) (e : ∀ x, g x = f x) : LocalFam 𝒳 S β g := by rwa [funext e]

theorem const (c : ℂ) : LocalFam 𝒳 S ‖c‖ fun _ => c • (1 : Op (Site L) q) where
  supp _ := (SupportedOn.one S).smul c
  loc _ _ _ := rfl
  digits u := by rw [digitNorm_const, norm_smul]; exact mul_le_of_le_one_right (norm_nonneg c) norm_one.le

theorem one : LocalFam 𝒳 S 1 fun _ => (1 : Op (Site L) q) :=
  ((const (1 : ℂ)).mono Subset.rfl (by simp)).congr fun _ => (one_smul ℂ _).symm

theorem mul (h : LocalFam 𝒳 S β f) (h' : LocalFam 𝒳 S β' g) : LocalFam 𝒳 S (β * β') fun x => f x * g x where
  supp x := (h.supp x).mul (h'.supp x)
  loc x x' hx := by rw [h.loc x x' hx, h'.loc x x' hx]
  digits u := (digitNorm_mul_le 𝒳.one_le_R _ _).trans
    (mul_le_mul (h.digits u) (h'.digits u) (digitNorm_nonneg 𝒳.one_le_R) h.nonneg)

theorem add (h : LocalFam 𝒳 S β f) (h' : LocalFam 𝒳 S β' g) : LocalFam 𝒳 S (β + β') fun x => f x + g x where
  supp x := (h.supp x).add (h'.supp x)
  loc x x' hx := by rw [h.loc x x' hx, h'.loc x x' hx]
  digits u := (digitNorm_add_le 𝒳.one_le_R _ _).trans (add_le_add (h.digits u) (h'.digits u))

theorem smul (c : ℂ) (h : LocalFam 𝒳 S β f) : LocalFam 𝒳 S (‖c‖ * β) fun x => c • f x where
  supp x := (h.supp x).smul c
  loc x x' hx := by rw [h.loc x x' hx]
  digits u := by
    rw [digitNorm_smul (R := 𝒳.R) c fun y => f (u, y)]
    exact mul_le_mul_of_nonneg_left (h.digits u) (norm_nonneg c)

theorem sum {ι : Type*} (s : Finset ι) {β : ι → ℝ} {f : ι → 𝒳.Cfg → Op (Site L) q}
    (h : ∀ i ∈ s, LocalFam 𝒳 S (β i) (f i)) : LocalFam 𝒳 S (∑ i ∈ s, β i) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (𝒳 := 𝒳) (S := S) (q := q) (0 : ℂ)
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h1

/-- Propagators of local families. -/
theorem prop {𝒜 : ℝ → 𝒳.Cfg → Op (Site L) q} (h : ∀ s, |s| ≤ 1 → LocalFam 𝒳 S β (𝒜 s))
    (hS : ∀ s x, SupportedOn S (𝒜 s x)) (hc : ∀ x, Continuous fun s => 𝒜 s x) {t : ℝ}
      (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LocalFam 𝒳 S (Real.exp β) (fun x => GibbsDepth.prop (fun s => 𝒜 s x) t) ∧
      LocalFam 𝒳 S (Real.exp β) (fun x => GibbsDepth.propInv (fun s => 𝒜 s x) t) := by
  have hβ : 0 ≤ β := (h 0 (by simp)).nonneg
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hexp : Real.exp (β * |t|) ≤ Real.exp β := Real.exp_le_exp.mpr (mul_le_of_le_one_right hβ ht1)
  -- only the generator on the unit interval matters
  have hagree : ∀ x x', 𝒳.AgreeOn S x x' → ∀ s ∈ Set.uIcc 0 t, 𝒜 s x = 𝒜 s x' := fun x x' hx s hs => by
    rw [Set.uIcc_of_le ht.1] at hs
    exact (h s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans ht.2)).loc x x' hx
  have hdys : ∀ (B B' : ℝ → Op (Site L) q), (∀ s ∈ Set.Icc 0 t, B s = B' s) → ∀ k, ∀ s ∈ Set.Icc 0 t,
      dyson B k s = dyson B' k s := by
    intro B B' hB k
    induction k with
    | zero => intro s _; rfl
    | succ k ih =>
      intro s hs
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hs.1] at hr
      have hr' : r ∈ Set.Icc 0 t := ⟨hr.1, hr.2.trans hs.2⟩
      beta_reduce
      rw [ih r hr', hB r hr']
  have hprop : ∀ (B B' : ℝ → Op (Site L) q), (∀ s ∈ Set.Icc 0 t, B s = B' s) →
      GibbsDepth.prop B t = GibbsDepth.prop B' t := fun B B' hB => by
    rw [GibbsDepth.prop, GibbsDepth.prop]
    exact tsum_congr fun k => hdys B B' hB k t ⟨ht.1, le_rfl⟩
  have hsupp : ∀ x, SupportedOn S (GibbsDepth.prop (fun s => 𝒜 s x) t) := fun x =>
    supportedOn_prop (hc x) (fun s => hS s x) t
  refine ⟨⟨hsupp, fun x x' hx => ?_, fun u => ?_⟩, ⟨fun x => ?_, fun x x' hx => ?_, fun u => ?_⟩⟩
  · exact hprop _ _ fun s hs => hagree x x' hx s (by rwa [Set.uIcc_of_le ht.1])
  · exact (digitNorm_prop_le 𝒳.one_le_R (A := fun y s => 𝒜 s (u, y)) (fun y => hc _) hβ
      fun s hs => (h s (hs.trans ht1)).digits u).trans hexp
  · exact (hsupp x).of_mul_eq_one (prop_mul_propInv (hc x) t)
  · rw [propInv, propInv]
    exact congrArg _ (hprop _ _ fun s hs => by rw [hagree x x' hx s (by rwa [Set.uIcc_of_le ht.1])])
  · exact (digitNorm_propInv_le 𝒳.one_le_R (A := fun y s => 𝒜 s (u, y)) (fun y => hc _) hβ
      fun s hs => (h s (hs.trans ht1)).digits u).trans hexp

end LocalFam

/-! ### Letters from local families -/

variable {ρ : ℕ} {A c : ℝ}

/-- A local family of operators with norm at most `c` is `c` times a letter. -/
def Letter.ofLocal (h : LocalFam 𝒳 S β f) (hd : DiamLE S ρ) (hc : 0 < c) (hn : ∀ x, ‖f x‖ ≤ c)
    (hβ : β ≤ A * c) :
    Letter 𝒳 (id : Site L → Site L) q ρ A where
  op x := (c⁻¹ : ℂ) • f x
  patch := S
  diam := hd
  supp x := by rw [spinsAt_id]; exact (h.supp x).smul _
  loc x x' hx := by rw [h.loc x x' hx]
  norm_le x := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_one]
    exact hn x
  digits u := by
    rw [digitNorm_smul (R := 𝒳.R) (c⁻¹ : ℂ) fun y => f (u, y), norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hc.le,
      inv_mul_le_iff₀ hc, mul_comm c]
    exact (h.digits u).trans hβ

theorem Letter.smul_ofLocal (h : LocalFam 𝒳 S β f) (hd : DiamLE S ρ) (hc : 0 < c) (hn : ∀ x, ‖f x‖ ≤ c)
    (hβ : β ≤ A * c) (x : 𝒳.Cfg) : (c : ℂ) • (Letter.ofLocal h hd hc hn hβ).op x = f x := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Letter.ofLocal, smul_smul, mul_inv_cancel₀ hc', one_smul]

theorem Words.ofLocal {Λ μ : ℝ} (h : LocalFam 𝒳 S β f) (hd : DiamLE S ρ) (hc : 0 < c) (hn : ∀ x, ‖f x‖ ≤ c)
    (hβ : β ≤ A * c) : Words 𝒳 (id : Site L → Site L) ρ A Λ μ (c * Λ) μ f := by
  refine ((Words.letter (c : ℂ) (Letter.ofLocal h hd hc hn hβ)).mono (le_of_eq ?_) le_rfl).congr fun x =>
    (Letter.smul_ofLocal h hd hc hn hβ x).symm
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le]

theorem Letter.localFam (a : Letter 𝒳 (id : Site L → Site L) q ρ A) : LocalFam 𝒳 a.patch A a.op where
  supp x := by have := a.supp x; rwa [spinsAt_id] at this
  loc := a.loc
  digits := a.digits

end LocalFam

/-! ### Lists of local gates -/

section GateLists
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {𝒳 : Bits L} {κ : Type*} {S : κ → Finset (Site L)} {β : ℝ}
  {v vi : κ → 𝒳.Cfg → Op (Site L) q}

/-- **Invertible local families** `v k` with the inverses `vi k`, acting on the sets `S k`. -/
structure LocalGates (𝒳 : Bits L) (S : κ → Finset (Site L)) (β : ℝ) (v vi : κ → 𝒳.Cfg → Op (Site L) q) :
  Prop where
  op : ∀ k, LocalFam 𝒳 (S k) β (v k)
  inv : ∀ k, LocalFam 𝒳 (S k) β (vi k)
  op_inv : ∀ k x, v k x * vi k x = 1
  inv_op : ∀ k x, vi k x * v k x = 1

namespace LocalGates

/-- The gate with the index `k` at the input `x`. -/
def gate (hG : LocalGates 𝒳 S β v vi) (x : 𝒳.Cfg) (k : κ) : Gate (Site L) q where
  supp := S k
  op := v k x
  inv := vi k x
  supp_op := (hG.op k).supp x
  supp_inv := (hG.inv k).supp x
  op_inv := hG.op_inv k x
  inv_op := hG.inv_op k x

theorem swap (hG : LocalGates 𝒳 S β v vi) : LocalGates 𝒳 S β vi v := ⟨hG.inv, hG.op, hG.inv_op, hG.op_inv⟩

/-- The indices of the gates that act on an operator on `Z`. They do not depend on the input. -/
def hits (S : κ → Finset (Site L)) (l : List κ) (Z : Finset (Site L)) : List κ :=
    reached S (fun _ => False) l Z

/-- The sites that are reached from `Z`. -/
def spread (S : κ → Finset (Site L)) (l : List κ) (Z : Finset (Site L)) : Finset (Site L) :=
  Z ∪ suppUnion S (hits S l Z)

theorem hit_gate (hG : LocalGates 𝒳 S β v vi) (x : 𝒳.Cfg) (l : List κ) (Z : Finset (Site L)) :
    hit (l.map (hG.gate x)) Z = (hits S l Z).map (hG.gate x) := hit_map _ _ _

theorem cone_gate (hG : LocalGates 𝒳 S β v vi) (x : 𝒳.Cfg) (l : List κ) (Z : Finset (Site L)) :
    cone (l.map (hG.gate x)) Z = spread S l Z := cone_map _ _ _

/-- Products of gates that act inside a set `X`. -/
theorem prod_localFam (hG : LocalGates 𝒳 S β v vi) {X : Finset (Site L)} (l : List κ)
    (hl : ∀ k ∈ l, S k ⊆ X) :
    LocalFam 𝒳 X (β ^ l.length) (fun x => gprod (l.map (hG.gate x))) ∧
      LocalFam 𝒳 X (β ^ l.length) (fun x => ginv (l.map (hG.gate x))) := by
  induction l with
  | nil => exact ⟨by simpa using LocalFam.one, by simpa using LocalFam.one⟩
  | cons k l ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hl j (List.mem_cons_of_mem k hj)
    have hk := hl k List.mem_cons_self
    constructor
    · have h3 := ((hG.op k).mono hk le_rfl).mul h1
      rw [List.length_cons, pow_succ']
      exact h3.congr fun x => by rw [List.map_cons, gprod_cons]; rfl
    · have h3 := h2.mul ((hG.inv k).mono hk le_rfl)
      rw [List.length_cons, pow_succ]
      exact h3.congr fun x => by rw [List.map_cons, ginv_cons]; rfl

theorem norm_gprod_le (hG : LocalGates 𝒳 S β v vi) (x : 𝒳.Cfg) (l : List κ) :
    ‖ginv (l.map (hG.gate x))‖ * ‖gprod (l.map (hG.gate x))‖ ≤ (l.map fun k => ‖vi k x‖ * ‖v k x‖).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, gprod_cons, ginv_cons]
    calc _ ≤ (‖ginv (l.map (hG.gate x))‖ * ‖vi k x‖) * (‖v k x‖ * ‖gprod (l.map (hG.gate x))‖) :=
          mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity)
      _ = ‖vi k x‖ * ‖v k x‖ * (‖ginv (l.map (hG.gate x))‖ * ‖gprod (l.map (hG.gate x))‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

/-- **Conjugation of a letter** by a list of gates. From every patch of diameter `ρ` the gates reach at most
the distance `d`, at most `m` of them act, and the product of their norms is at most `Γ`. -/
theorem exists_conj_letter (hG : LocalGates 𝒳 S β v vi) (l : List κ) {ρ d m : ℕ} {Γ A : ℝ} (hβ : 1 ≤ β)
    (hΓ : 1 ≤ Γ)
    (hspread : ∀ Z, DiamLE Z ρ → spread S l Z ⊆ thicken Z d)
      (hcount : ∀ Z, DiamLE Z ρ → (hits S l Z).length ≤ m)
    (hnorm : ∀ Z, DiamLE Z ρ → ∀ x, ((hits S l Z).map fun k => ‖vi k x‖ * ‖v k x‖).prod ≤ Γ)
    (a : Letter 𝒳 (id : Site L → Site L) q ρ A) :
    ∃ a' : Letter 𝒳 (id : Site L → Site L) q (ρ + 2 * d) (A * β ^ (2 * m)),
      ∀ x, ginv (l.map (hG.gate x)) * a.op x * gprod (l.map (hG.gate x)) = (Γ : ℂ) • a'.op x := by
  set X := thicken a.patch d with hX
  have ha := a.localFam
  have hsub : ∀ k ∈ hits S l a.patch, S k ⊆ X := fun k hk =>
    ((subset_suppUnion hk).trans subset_union_right).trans (hspread _ a.diam)
  obtain ⟨h1, h2⟩ := hG.prod_localFam (hits S l a.patch) hsub
  have h3 := (h2.mul (ha.mono (subset_thicken _ _) le_rfl)).mul h1
  have e : ∀ x, ginv (l.map (hG.gate x)) * a.op x * gprod (l.map (hG.gate x)) =
      ginv ((hits S l a.patch).map (hG.gate x)) * a.op x * gprod ((hits S l a.patch).map (hG.gate x)) :=
        fun x => by
    rw [conj_eq_hit _ (ha.supp x), hG.hit_gate]
  have hA : 0 ≤ A := ha.nonneg
  have hΓ0 : 0 < Γ := by linarith
  have hn : ∀ x, ‖ginv ((hits S l a.patch).map (hG.gate x)) * a.op x *
    gprod ((hits S l a.patch).map (hG.gate x))‖ ≤
      Γ := fun x => by
    calc _ ≤ ‖ginv ((hits S l a.patch).map (hG.gate x))‖ * 1 * ‖gprod ((hits S l a.patch).map (hG.gate x))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (a.norm_le x) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ _ := by rw [mul_one]; exact (hG.norm_gprod_le x _).trans (hnorm _ a.diam x)
  have hd : β ^ (hits S l a.patch).length * A * β ^ (hits S l a.patch).length ≤ A * β ^ (2 * m) * Γ := by
    have h4 : β ^ (hits S l a.patch).length ≤ β ^ m := pow_le_pow_right₀ hβ (hcount _ a.diam)
    calc _ ≤ β ^ m * A * β ^ m := by gcongr
      _ = A * β ^ (2 * m) := by rw [two_mul, pow_add]; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hΓ
  exact ⟨Letter.ofLocal h3 (a.diam.thicken d) hΓ0 hn hd, fun x => by rw [Letter.smul_ofLocal, e]⟩

end LocalGates

/-- **Conjugation of word sums** by a list of gates. Every letter costs a factor `Γ`. -/
theorem NearWords.conj_gates (hG : LocalGates 𝒳 S β v vi) (l : List κ) {ρ d m : ℕ} {Γ Γ' A Λ Λ' μ P M δ : ℝ}
    (hβ : 1 ≤ β) (hΓ : 1 ≤ Γ) (hspread : ∀ Z, DiamLE Z ρ → LocalGates.spread S l Z ⊆ thicken Z d)
    (hcount : ∀ Z, DiamLE Z ρ → (LocalGates.hits S l Z).length ≤ m)
    (hnorm : ∀ Z, DiamLE Z ρ → ∀ x, ((LocalGates.hits S l Z).map fun k => ‖vi k x‖ * ‖v k x‖).prod ≤ Γ)
    (hΓ' : ∀ x, (l.map fun k => ‖vi k x‖ * ‖v k x‖).prod ≤ Γ') (hδ : 0 ≤ δ) (hΛ' : 0 ≤ Λ') (hΛ : Γ * Λ' ≤ Λ)
    {f : 𝒳.Cfg → Op (Site L) q} (h : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ P M δ f) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * d) (A * β ^ (2 * m)) Λ' μ P M (Γ' * δ)
      fun x => ginv (l.map (hG.gate x)) * f x * gprod (l.map (hG.gate x)) := by
  obtain ⟨g, ⟨n, c, w, h1, h2, h3⟩, h4⟩ := h
  choose φ hφ using hG.exists_conj_letter l hβ hΓ hspread hcount hnorm (A := A)
  have hΓ0 : 0 ≤ Γ := by linarith
  have hw : ∀ (w : List (Letter 𝒳 (id : Site L → Site L) q ρ A)) x,
      ginv (l.map (hG.gate x)) * Letter.prod w x * gprod (l.map (hG.gate x)) =
        ((Γ ^ w.length : ℝ) : ℂ) • Letter.prod (w.map φ) x := fun w x => by
    induction w with
    | nil => simp [Letter.prod]
    | cons a w ih =>
      have e1 : ∀ {ρ A} (b : Letter 𝒳 (id : Site L → Site L) q ρ A) w, Letter.prod (b :: w) x =
          b.op x * Letter.prod w x := fun b w => by simp [Letter.prod]
      rw [List.map_cons, e1, e1, List.length_cons]
      calc _ = (ginv (l.map (hG.gate x)) * a.op x * gprod (l.map (hG.gate x))) *
            (ginv (l.map (hG.gate x)) * Letter.prod w x * gprod (l.map (hG.gate x))) := by
            simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]
        _ = _ := by
            rw [hφ, ih, smul_mul_smul_comm, pow_succ']
            push_cast
            rfl
  refine ⟨fun x => ginv (l.map (hG.gate x)) * g x * gprod (l.map (hG.gate x)),
    ⟨n, fun i => c i * ((Γ ^ (w i).length : ℝ) : ℂ), fun i => (w i).map φ, ?_, ?_, fun x => ?_⟩, fun x => ?_⟩
  · refine le_trans (sum_le_sum fun i _ => ?_) h1
    rw [List.length_map, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hΓ0 _), mul_assoc,
      ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hΛ _) (norm_nonneg _)
  · simpa only [List.length_map] using h2
  · beta_reduce
    rw [h3 x, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hw, smul_smul]
  · have e : ginv (l.map (hG.gate x)) * f x * gprod (l.map (hG.gate x)) -
        ginv (l.map (hG.gate x)) * g x * gprod (l.map (hG.gate x)) =
        ginv (l.map (hG.gate x)) * (f x - g x) * gprod (l.map (hG.gate x)) := by noncomm_ring
    rw [e]
    calc _ ≤ ‖ginv (l.map (hG.gate x))‖ * δ * ‖gprod (l.map (hG.gate x))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (h4 x) (norm_nonneg _))) (norm_nonneg _))
      _ = ‖ginv (l.map (hG.gate x))‖ * ‖gprod (l.map (hG.gate x))‖ * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hG.norm_gprod_le x l).trans (hΓ' x)) hδ

end GateLists

end Families

end LocalExpectations
