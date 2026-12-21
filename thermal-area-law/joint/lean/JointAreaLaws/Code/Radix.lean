import JointAreaLaws.Code.Traverse

/-! Stable binary radix sorting on sequential tapes. Neither input order nor random access to the tape is assumed. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A B : Type} [Format A] [Format B] {C : Tape I}
    {L : I → List A} {x : I → B} {n : I → ℕ}

theorem Reads.flatWith (h : Reads C L) (hi : Items C.r L) (p : Reads C x)
    (hs : Size C.r x) {E : Type} [Format E] (F : I → A → List E)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Small D.r (fun j => C.r (f j)) → Calc D (fun j => x (f j)) →
      Calc D y → (∀ j,y j ∈ L (f j)) → Calc D (fun j => F (f j) (y j))) :
    Reads C fun i => (L i).flatMap (F i) := by
  have he := h.scan hi (fun i _ => x i) (fun i => byIndex (L i) fun _ => F i)
    p (Sized.const _ hs) fun J D f k hr hx hy =>
      ((hf _ _ _ _ hr hx hy (fun _ => List.get_mem _ _)).congr
        (g' := fun j => byIndex (L (f j)) (fun _ => F (f j)) (k j)) (fun j => by
        simp [byIndex,(k j).isLt])).pair hx
  exact he.fst.congr fun i => range_flat _ _

theorem Reads.filterWith (h : Reads C L) (hi : Items C.r L) (p : Reads C x)
    (hs : Size C.r x) (F : I → A → Bool)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Small D.r (fun j => C.r (f j)) → Calc D (fun j => x (f j)) →
      Calc D y → (∀ j,y j ∈ L (f j)) → Calc D (fun j => F (f j) (y j))) :
    Reads C fun i => (L i).filter (F i) := by
  apply (h.flatWith hi p hs (fun i y => if F i y then [y] else []) fun J D f y hr hx hy hm =>
    (hf J D f y hr hx hy hm).ite (hy.cons (Calc.const _ [])) (Calc.const _ [])).congr
  intro i
  induction L i with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]
    split <;> simp

def low (k z : ℕ) := decide (z / 2^k % 2 = 0)
def radix (F : A → ℕ) (L : List A) : ℕ → List A
  | 0 => L
  | k+1 =>
    let l := radix F L k
    let p a := low k (F a)
    l.filter p ++ l.filter fun x => !p x

omit [Format A] in
theorem radix_perm (F : A → ℕ) (L : List A) (k : ℕ) : (radix F L k).Perm L := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact (List.filter_append_perm _ _).trans ih

omit [Format A] in
theorem radix_low (F : A → ℕ) (L : List A) (k : ℕ) :
    (radix F L k).Pairwise (fun x y => F x % 2^k ≤ F y % 2^k) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.mod_one,radix]
    induction L <;> simp_all
  | succ k ih =>
    rw [radix,List.pairwise_append]
    let p (x : A) := low k (F x)
    have hz (x) (h : p x = true) : F x % 2^(k+1) = F x % 2^k := by
      rw [pow_succ,Nat.mod_mul,of_decide_eq_true h,Nat.mul_zero,Nat.add_zero]
    have ho (x) (h : (!p x) = true) : F x % 2^(k+1) = F x % 2^k + 2^k := by
      have hh : F x / 2^k % 2 ≠ 0 := by simpa [p,low] using h
      rw [pow_succ,Nat.mod_mul,(Nat.mod_two_eq_zero_or_one _).resolve_left hh,Nat.mul_one]
    refine ⟨(ih.filter p).imp_of_mem ?_,(ih.filter (fun x => !p x)).imp_of_mem ?_,?_⟩
    · intro x y hx hy he
      rw [hz x (List.mem_filter.mp hx).2,hz y (List.mem_filter.mp hy).2];exact he
    · intro x y hx hy he
      rw [ho x (List.mem_filter.mp hx).2,ho y (List.mem_filter.mp hy).2]
      exact Nat.add_le_add_right he _
    intro x hx y hy
    rw [hz x (List.mem_filter.mp hx).2,ho y (List.mem_filter.mp hy).2]
    exact le_trans (Nat.mod_lt _ (by positivity : 0 < 2^k)).le (Nat.le_add_left _ _)

omit [Format A] in
theorem radix_sorted (F : A → ℕ) (L : List A) (k : ℕ) (hk : ∀ a ∈ L,F a < 2^k) :
    (radix F L k).Pairwise (fun x y => F x ≤ F y) := by
  refine (radix_low F L k).imp_of_mem ?_
  intro x y hx hy he
  rw [Nat.mod_eq_of_lt (hk x ((radix_perm _ _ _).mem_iff.mp hx)),
      Nat.mod_eq_of_lt (hk y ((radix_perm _ _ _).mem_iff.mp hy))] at he
  exact he

theorem Reads.radix (h : Reads C L) (hi : Items C.r L)
    (hn : Reads C n) (hs : Small C.r n) (F : I → A → ℕ)
    (hf : ∀ (J : Type) (D : Context J) (f : J → I) (y : J → A),
      Small D.r (fun j => C.r (f j)) → Calc D y → (∀ j,y j ∈ L (f j)) →
      Calc D (fun j => F (f j) (y j))) :
    Reads C fun i => Code.radix (F i) (L i) (n i) := by
  apply hn.counted hs (fun i => Code.radix (F i) (L i)) h
  · apply Items.room ((hi.reindex owner).of_mem (fun j _ e => (radix_perm _ _ (turn j)).mem_iff.mp e))
    exact (h.length_bound.reindex owner).mono (fun j => (radix_perm _ _ _).length_eq.le)
  · intro J D f k hr _ hk he hx
    have ht : Small D.r k := hr.symm ▸ (hs.reindex f).mono (a := k) (fun j => (hk j).le)
    have hu : Items D.r (fun j => Code.radix (F (f j)) (L (f j)) (k j)) := hr.symm ▸ (hi.reindex f).of_mem (T := fun j => Code.radix (F (f j)) (L (f j)) (k j)) (fun j _ e => (radix_perm _ _ _).mem_iff.mp e)
    let P j x := low (k j) (F (f j) x)
    have hh (K : Type) (E : Context K) (g : K → J) (z : K → A)
        (hg : Small E.r (fun i => D.r (g i))) (hc : Calc E (fun i => k (g i))) (hz : Calc E z)
        (hm : ∀ i,z i ∈ Code.radix (F (f (g i))) (L (f (g i))) (k (g i))) :
        Calc E (fun i => P (g i) (z i)) :=
      let hw := hf K E (f ∘ g) z ((congrArg (fun a : J → ℕ => Small E.r (fun i => a (g i))) hr).mp hg) hz
        (fun i => (radix_perm _ _ _).mem_iff.mp (hm i))
      ((hw.div ((Calc.const E 2).pow hc (hg.trans (ht.reindex g)))).mod
        (Calc.const _ 2)).eq (Calc.const _ 0)
    exact (hx.filterWith hu he ht.encoded P hh).append
      (hx.filterWith hu he ht.encoded (fun j z => !P j z)
        (fun _ _ _ _ a b c d => (hh _ _ _ _ a b c d).not))
      (hu.of_mem fun _ _ e => (List.mem_filter.mp e).1)


end JointAreaLaws.Code
