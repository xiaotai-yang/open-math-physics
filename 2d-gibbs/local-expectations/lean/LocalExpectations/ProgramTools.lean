import LocalExpectations.RandomPrograms

/-!
# Tools for programs

* `HasSize.extend_mem`, `NatSize.extend_mem`: a circuit that is only given for admissible memories is the
  restriction of a circuit for all memories, with the same number of gates. The interpreter needs circuits
  for all memories.
* `exists_select_bits`: the interpreter applies one of many functions, which is chosen by the bits in a
  register.
* `Program.Leads`: from every memory in one set the program leads to memories in another set, for all
  results of the coins. There are rules for sequences of programs.
* `abs_expect_sub_const_le`: the mean of a number that is nearly constant.
-/

noncomputable section
open Finset

namespace LocalExpectations

open Source Program

/-! ### Circuits for admissible inputs only -/

/-- **Extension of a circuit.** Let the bits and tables of the source `S` be restrictions of those of `S'`
along the map `f`. A computation from `S` is the restriction of a computation from `S'` with the same number
of gates. -/
theorem HasSize.exists_extension {X Y κ : Type*} {S : Source Y} {S' : Source X} (f : Y → X)
    (hb : ∀ u ∈ S.wire, ∃ u' ∈ S'.wire, ∀ y, u' (f y) = u y)
    (ht : ∀ p ∈ S.table, ∃ T', (p.1, T') ∈ S'.table ∧ ∀ i y, T' i (f y) = p.2 i y)
    {s : ℕ} {F : Y → κ → Bool} (hF : HasSize S s F) :
    ∃ F' : X → κ → Bool, HasSize S' s F' ∧ ∀ y k, F' (f y) k = F y k := by
  classical
  have key : ∀ {S : Source Y} {T : Set (Y → Bool)} {s : ℕ}, Computes S T s → ∀ {S' : Source X},
      (∀ u ∈ S.wire, ∃ u' ∈ S'.wire, ∀ y, u' (f y) = u y) →
      (∀ p ∈ S.table, ∃ T', (p.1, T') ∈ S'.table ∧ ∀ i y, T' i (f y) = p.2 i y) →
      ∃ lift : (Y → Bool) → (X → Bool), (∀ u ∈ T, ∀ y, lift u (f y) = u y) ∧ Computes S' (lift '' T) s := by
    intro S T s h
    induction h with
    | @done S T s h =>
      intro S' hb _
      refine ⟨fun u => if hu : u ∈ S.wire then (hb u hu).choose else fun _ => false, fun u hu y =>
          ?_, .done ?_⟩
      · change (if hu : u ∈ S.wire then (hb u hu).choose else fun _ => false) (f y) = u y
        rw [dif_pos (h hu)]
        exact (hb u (h hu)).choose_spec.2 y
      · rintro _ ⟨u, hu, rfl⟩
        beta_reduce
        rw [dif_pos (h hu)]
        exact (hb u (h hu)).choose_spec.1
    | @step S T s c g hg _ ih =>
      intro S' hb ht
      have hg' : ∃ g', S'.Step g' c ∧ ∀ y, g' (f y) = g y := by
        cases hg with
        | @gate u v hu hv f₀ =>
          obtain ⟨u', hu', h1⟩ := hb u hu
          obtain ⟨v', hv', h2⟩ := hb v hv
          exact ⟨_, .gate hu' hv' f₀, fun y => by rw [h1, h2]⟩
        | @load l T hT a ha hl =>
          obtain ⟨T', hT', h1⟩ := ht _ hT
          let φ : (Y → Bool) → (X → Bool) := fun u => if hu : u ∈ S.wire then (hb u hu).choose else fun _ =>
              false
          have hφ (u) (hu : u ∈ S.wire) : φ u ∈ S'.wire ∧ ∀ y, φ u (f y) = u y := by
            have h2 : φ u = (hb u hu).choose := dif_pos hu
            rw [h2]
            exact (hb u hu).choose_spec
          refine ⟨_, .load hT' (a.map φ) (fun u hu => ?_) (by rw [List.length_map, hl]), fun y => ?_⟩
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            exact (hφ v (ha v hv)).1
          · have h2 : ((a.map φ).map fun u => u (f y)) = a.map fun u => u y := by
              rw [List.map_map]
              exact List.map_congr_left fun u hu => (hφ u (ha u hu)).2 y
            change T' (bitVal ((a.map φ).map fun u => u (f y))) (f y) = T (bitVal (a.map fun u => u y)) y
            rw [h2]
            exact h1 _ y
      obtain ⟨g', hg', h1⟩ := hg'
      obtain ⟨lift, h2, h3⟩ := ih (S' := S'.adjoin {g'}) (fun u hu => by
        rcases hu with (hu | hu) | hu
        · obtain ⟨u', hu', h2⟩ := hb u (Or.inl hu)
          exact ⟨u', wire_subset (le_adjoin _ _) hu', h2⟩
        · rw [hu]
          exact ⟨g', subset_wire_adjoin _ _ rfl, h1⟩
        · obtain ⟨u', hu', h2⟩ := hb u (Or.inr hu)
          exact ⟨u', wire_subset (le_adjoin _ _) hu', h2⟩) ht
      exact ⟨lift, h2, .step hg' h3⟩
  obtain ⟨lift, h1, h2⟩ := key hF hb ht
  refine ⟨fun x k => lift (fun y => F y k) x, h2.subset ?_, fun y k => h1 _ ⟨k, rfl⟩ y⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨_, ⟨k, rfl⟩, rfl⟩

/-- **Circuits for admissible memories.** A circuit that is only given for the memories `M v` is the
restriction of a circuit for all memories. -/
theorem HasSize.extend_mem {V κ : Type*} {M : V → Mem} {N s : ℕ} {F : V → κ → Bool}
    (hF : HasSize (Source.memOf M N) s F) :
    ∃ F' : Mem → κ → Bool, HasSize (Source.mem N) s F' ∧ ∀ v k, F' (M v) k = F v k :=
  hF.exists_extension M (fun u hu => by
    rcases hu with ⟨a, ha, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨fun m => m a, Or.inl ⟨a, ha, rfl⟩, fun _ => rfl⟩
    · exact ⟨fun _ => c, Or.inr ⟨c, rfl⟩, fun _ => rfl⟩) fun p hp => by
    obtain ⟨base, h1, h2⟩ := hp
    exact ⟨fun i m => m (base + i), ⟨base, h1, rfl⟩, fun i v => by rw [h2]⟩

theorem NatSize.extend_mem {V : Type*} {M : V → Mem} {N s w : ℕ} {n : V → ℕ}
    (hn : NatSize (Source.memOf M N) s n) (hw : ∀ v, n v < 2 ^ w) :
    ∃ n' : Mem → ℕ, NatSize (Source.mem N) s n' ∧ (∀ m, n' m < 2 ^ w) ∧ ∀ v, n' (M v) = n v := by
  obtain ⟨F', h1, h2⟩ := HasSize.extend_mem hn
  refine ⟨fun m => LocalExpectations.ofDigits fun i : Fin w =>
      F' m i, NatSize.ofDigits (h1.wire fun i : Fin w => (i : ℕ)),
    fun m => ofDigits_lt _, fun v => ?_⟩
  simp only [h2]
  exact ofDigits_testBit (hw v)

/-! ### Selection by the bits of a register -/

/-- **One of many functions, chosen by the bits of a register.** Let `F φ` be functions of the memory below
`N` with circuits of size `s`, one for every value `φ` of the bits in a register. The bit `x` of the
register is at the address `ra x`. There is a routine that applies the function `F φ` for the value `φ` in
the memory. -/
theorem exists_select_bits {Φ κ : Type*} [Fintype Φ] [Fintype κ] {N N₁ B s w : ℕ}
    {F : (Φ → Bool) → Mem → κ → Bool} (hF : ∀ φ, HasSize (Source.mem N) s (F φ))
    {out : (Φ → Bool) → κ → ℕ} (hout : ∀ φ, Function.Injective (out φ)) (hN : ∀ φ k, out φ k < N)
    (hN₁ : N + s + Fintype.card κ + 2 ≤ N₁) (hw : N₁ ≤ 2 ^ w) (hB : N₁ ≤ B) {ra : Φ → ℕ}
    (hra : ∀ x, ra x < B) :
    ∃ R : Routine B, R.init.cost ≤ selectSize κ 0 s * (w + 3) ^ 2 * 2 ^ Fintype.card Φ ∧
      R.run.cost ≤ selectSize κ 0 s * (8 * (w + 3) ^ 2 * (Fintype.card Φ + 1)) + 2 * Fintype.card Φ + 2 ∧
      ∀ m ∈ R.ok, ∀ t ∈ (R.run.law m).support,
        (∀ k, t (out (fun x => m (ra x)) k) = F (fun x => m (ra x)) m k) ∧
        (∀ a < N, (∀ k, a ≠ out (fun x => m (ra x)) k) → t a = m a) ∧ ∀ a, N₁ ≤ a → a < B → t a = m a := by
  classical
  let e := Fintype.equivFin Φ
  let val : Fin (2 ^ Fintype.card Φ) → Φ → Bool := fun i x => (i : ℕ).testBit (e x)
  set reg : List ℕ := List.ofFn fun i : Fin (Fintype.card Φ) => ra (e.symm i) with hreg
  have hlen : reg.length = Fintype.card Φ := List.length_ofFn
  obtain ⟨R, h1, h2, h3⟩ := exists_select (F := fun i => F (val i)) (out :=
      fun i => out (val i)) (fun i => hF _)
    (fun i => hout _) (fun i => hN _) hN₁ hw hB reg fun a ha => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      exact hra _
  rw [hlen] at h1 h2
  refine ⟨R, h1, h2, fun m hm => ?_⟩
  have hlt : m.nat reg < 2 ^ Fintype.card Φ := by
    have := m.nat_lt reg
    rwa [hlen] at this
  have h4 : val ⟨m.nat reg, hlt⟩ = fun x => m (ra x) := funext fun x => by
    change (m.nat reg).testBit (e x) = _
    rw [Mem.testBit_nat, dif_pos (by rw [hlen]; exact (e x).isLt)]
    simp [hreg]
  have h5 := h3 m hm ⟨m.nat reg, hlt⟩ rfl
  simp only [h4] at h5
  exact h5

/-! ### From one set of memories to another -/

/-- The program leads from every memory in `pre` to memories in `post`, for all results of the coins. -/
def Program.Leads (P : Program) (pre post : Set Mem) : Prop := ∀ m ∈ pre, ∀ t ∈ (P.law m).support, t ∈ post

theorem Program.Leads.append {P Q : Program} {I J K : Set Mem} (hP : P.Leads I J) (hQ : Q.Leads J K) :
    Program.Leads (P ++ Q) I K := fun m hm t ht => by
  rw [law_append] at ht
  obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  exact hQ u (hP m hm u hu) t ht

theorem Program.Leads.seq {P : ℕ → Program} {I : ℕ → Set Mem} (n : ℕ)
    (h : ∀ j < n, (P j).Leads (I j) (I (j + 1))) : (Program.seq P n).Leads (I 0) (I n) := by
  induction n generalizing P I with
  | zero =>
    intro m hm t ht
    have h1 : t ∈ (PMF.pure m).support := ht
    rw [PMF.mem_support_pure_iff] at h1
    rwa [h1]
  | succ n ih =>
    rw [Program.seq]
    exact (h 0 (Nat.succ_pos n)).append (ih fun j hj => h (j + 1) (Nat.succ_lt_succ hj))

theorem Program.Leads.of_pure {P : Program} {I J : Set Mem} (h : ∀ m ∈ I, ∃ t ∈ J, P.law m = PMF.pure t) :
    P.Leads I J := fun m hm t ht => by
  obtain ⟨t', h1, h2⟩ := h m hm
  rw [h2, PMF.mem_support_pure_iff] at ht
  rwa [ht]

/-- The mean of a function that is nearly constant. -/
theorem abs_expect_sub_const_le {α : Type*} {p : PMF α} {X : α → ℝ} {c δ : ℝ}
    (h : ∀ a ∈ p.support, |X a - c| ≤ δ) : |expect p X - c| ≤ δ := by
  have h1 := abs_expect_le h
  have h2 : expect p (fun a => X a - c) = expect p X - c := by
    have h3 := expect_add (p := p) (X := fun a => X a - c) (Y := fun _ => c) h (B' := |c|) fun _ _ => le_rfl
    simp only [sub_add_cancel, expect_const] at h3
    linarith
  rwa [h2] at h1

end LocalExpectations
