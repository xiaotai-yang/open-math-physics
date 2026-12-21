import JointAreaLaws.Shadow.Terms

/-! Embedding a fixed alphabet of endpoint gates into a varying larger index set, with all unused positions set to zero. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I A J : Type} [Fintype A] {G : Gauge I} {D : Context J} {f : J → I}
    {X : I → Type} [∀ i,Fintype (X i)] {S : Shape G X} {n : I → ℕ}
    {P : ∀ i,A → Op (X i)} {x : I → A → ℝ}
    {m : ∀ i,A ↪ Fin (n i)} {hn : Calc G.C n} {hs : Small G.w n}

theorem fixed_sum (F : I → A → ℂ) (h : ∀ a,Near G (fun i => F i a)) :
    Near G (fun i => ∑ a,F i a) := by
  classical
  generalize (univ : Finset A) = s
  induction s using Finset.induction_on with
  | empty => exact (Near.zero _).congr fun _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ => (sum_insert ha).symm

theorem grid_ite {b : I → Bool} {P Q : ∀ i,Op (X i)}
    (hb : Calc G.C b) (h : Grid S S P) (g : Grid S S Q) :
    Grid S S fun i => if b i then P i else Q i := by
  apply Grid.intro
  intro K E u x y he hx hy
  exact (Near.ite (he.lift hb) (h.visit he hx hy) (g.visit he hx hy)).congr
    fun _ => by split <;> rfl

theorem matrix_sum (P : ∀ i,A → Op (X i)) (h : ∀ a,Grid S S (fun i => P i a)) :
    Grid S S (fun i => ∑ a,P i a) := by
  classical
  generalize (univ : Finset A) = s
  induction s using Finset.induction_on with
  | empty => exact (Grid.zero _ _).congr fun _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ => (sum_insert ha).symm

def embedding (e : Code.Order A) {n : ℕ} (h : Fintype.card A ≤ n) : A ↪ Fin n :=
  e.toEmbedding.trans (Fin.castLEEmb h)

theorem known_embedding (G : Gauge I) (e : Code.Order A) (h : ∀ i,Fintype.card A ≤ n i) (a : A) :
    Calc G.C (fun i => (embedding e (h i) a).val) := Calc.const G.C (e a).val

theorem extend_add {B : Type} [AddCommMonoid B] {n : ℕ} (m : A ↪ Fin n) (x : A → B) (k : Fin n) :
    (∑ a,if m a = k then x a else 0) = Function.extend m x (fun _ => 0) k := by
  classical
  by_cases h : k ∈ Set.range m
  · obtain ⟨a,rfl⟩ := h
    rw [m.injective.extend_apply]
    simp
  rw [Function.extend_apply' _ _ _ h]
  exact sum_eq_zero fun a _ => if_neg (fun he => h ⟨a,he⟩)

theorem pad_matrix (hm : ∀ a,Calc G.C (fun i => (m i a).val))
    (h : ∀ a,Grid S S (fun i => P i a)) :
    Matrices (Shape.interval hn hs) S S fun i => Function.extend (m i) (P i) (fun _ => 0) := by
  apply Matrices.intro
  intro K E u k he hk
  have ht : Calc E (fun i => (k i).val) := hk
  let Q (i : K) a := if m (u i) a = k i then P (u i) a else 0
  apply (matrix_sum (S := S.lift he) Q ?_).congr fun _ => extend_add _ _ _
  intro a
  exact (grid_ite ((he.lift (hm a)).eq ht) ((h a).lift he) (Grid.zero _ _)).congr
    fun i => by simp [Q,Fin.val_inj]

theorem pad_weight (hm : ∀ a,Calc G.C (fun i => (m i a).val))
    (h : ∀ a,Acc G (fun i => x i a)) :
    Values (Shape.interval (G := G) hn hs) fun i k =>
      (Function.extend (m i) (x i) (fun _ => 0) k : ℝ) := by
  apply Values.intro
  intro K E u k he hk
  have ht : Calc E (fun i => (k i).val) := hk
  let F (i : K) a := ((if m (u i) a = k i then x (u i) a else 0:ℝ):ℂ)
  apply (fixed_sum (G := G.lift he) F ?_).congr
  · intro i;rw [← extend_add,Complex.ofReal_sum]
  intro a
  exact Near.ofReal ((Acc.ite ((he.lift (hm a)).eq ht) ((h a).lift he) (Acc.zero _)).congr
    fun i => by simp [Fin.val_inj])


end JointAreaLaws.Shadow
