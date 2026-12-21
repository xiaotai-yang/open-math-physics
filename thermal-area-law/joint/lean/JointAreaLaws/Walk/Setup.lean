import JointAreaLaws.Walk.Axis

/-! The common indexing convention for optimizers, numerical trials and stored fields. The fixed entry for the scalar gauge is the first basis state. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Engine Shadow Conditioning
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {a : Plan} {e : Code.Order A} {b : ℝ}

def cells (e : Code.Order A) (a : Plan) : Code.Order (a.Register A) :=
  lex (lex e e) (tuple e a.k)
def anchor (e : Code.Order A) (a : Plan) :=
  (cells e a).symm ⟨0,Fintype.card_pos⟩
def halfOrder (e : Code.Order A) (a : Plan) : Code.Order (Dir (a.Register A)) :=
  lex (cells e a) (lex (cells e a) (lex (alphabet Bool) (alphabet Bool)))
def order (e : Code.Order A) (a : Plan) : Code.Order (a.Axis A) :=
  Shadow.union (halfOrder e a) (halfOrder e a)

def config (e : Code.Order A) (a : Plan) (b : ℝ) :=
  a.settings b (anchor e a) (menu (order e a))

omit [DecidableEq A] in
theorem config_valid (e : Code.Order A) (ha : Plan.Alphabet A a) (hb : 0 ≤ b) (hc : b ≤ (a.u:ℝ)^2) :
    (config e a b).Valid := ha.valid hb hc _ (exhaustive _)

def indices (e : Code.Order A) (a : Plan) (v : a.Index A) := Code.table (order e a) v

structure Allowed (e : Code.Order A) (a : Plan) (b : ℝ) (v : a.Index A) : Prop where
  count : Bound a.steps v
  small : ((config e a b).fields v).small (2*a.ball b+1)

structure Stable (e : Code.Order A) (a : Plan) (b : ℝ) (v : a.Index A) : Prop where
  count : Bound a.steps v
  small : ((config e a b).fields v).small (2*a.ball b)

theorem Stable.allowed {v : a.Index A} (h : Stable e a b v) : Allowed e a b v :=
  ⟨h.count,h.small.1.trans (by linarith),h.small.2.trans (by linarith)⟩

theorem origin (e : Code.Order A) (a : Plan) (b : ℝ) :
    (config e a b).fields 0 = Field.Pair.zero _ _ := by
  have h₀ : (0 : a.Index A) ∘ Sum.inl = (0:Counts (Dir (a.Register A))) := rfl
  have h₁ : (0 : a.Index A) ∘ Sum.inr = (0:Counts (Dir (a.Register A))) := rfl
  simp only [Params.fields,windowL,windowR,h₀,h₁,Mesh.origin,Field.Pair.zero]

theorem Stable.zero (e : Code.Order A) (a : Plan) (hb : 0 ≤ b) : Stable e a b 0 := by
  refine ⟨(Bound.zero _).mono (Nat.zero_le _),?_⟩
  rw [origin]
  have he := a.ball_nn hb
  simp [Field.Pair.small,Field.Pair.zero,he]

variable {I : Type} {G : Shadow.Gauge I} {a : I → Plan} {L : ℕ} {b : I → ℝ}
    {v : ∀ i,(a i).Index A}

omit [DecidableEq A] in
theorem pin (h : Scale G L a) (e : Code.Order A) : (h.cell e).index fun i => anchor e (a i) :=
  (Calc.const _ (0:ℕ)).congr fun i => by
    change 0 = (cells e (a i) (anchor e (a i))).val
    simp [anchor]

omit [DecidableEq A] [Nonempty A] in
theorem sized (h : Scale G L a) (e : Code.Order A) (hv : ∀ i, Bound (a i).steps (v i)) :
    Size G.w (fun i => indices e (a i) (v i)) :=
  Coordinates.size (x := v) (axes (h.cell e)).small (fun i => order e (a i))
    h.steps.small.encoded hv

theorem materialize (h : Scale G L a) (b : I → ℝ)
    (hv : ∀ i, Bound (a i).steps (v i))
    (hc : Calc G.C (fun i => indices e (a i) (v i))) :
    Fields (h.cell e) (h.cell e) (fun i => (config e (a i) (b i)).fields (v i)) :=
  field (pin h e) h.mesh h.steps.small hv hc

omit [Nonempty A] in
theorem select (h : Scale G L a) (e : Code.Order A)
    (s : ∀ i,(a i).Index A → ℤ)
    (score : ∀ (J : Type) (D : Context J) (f : J → I) (v : ∀ j,(a (f j)).Index A),
      Extension G.C D f → (∀ j,Asked (menu (order e (a (f j)))) (s (f j)) (a (f j)).steps (v j)) →
      Calc D (fun j => indices e (a (f j)) (v j)) → Calc D (fun j => s (f j) (v j))) :
    Calc G.C (fun i => indices e (a i) (state (menu (order e (a i))) (s i) (a i).steps)) :=
  compute (axes (h.cell e)).width h.steps.known h.steps.size (fun i => order e (a i)) s score


end JointAreaLaws.Walk
