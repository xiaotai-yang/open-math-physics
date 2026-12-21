import ThermalSeparability.Typical.Reading

/-! A positive definite dominator removes the need to pad a rectangular
input and then pass to a limit. The same factors fix the input exactly. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

variable {u a b ε s k w K : ℝ} {W V : Matrix A B ℂ}
  {P : Powers.Site A} {L J : Plan A} {I T : List (Cut A)}

def Stored (W : Matrix A B ℂ) (L : Plan A) (s : ℝ) :=
  ∃ F : Word A, shape F = L ∧ Good F ∧ product F * W = W ∧ levy F 0 ≤ s

omit [Fintype B] [DecidableEq B] in
theorem Stored.nil (W : Matrix A B ℂ) : Stored W [] 0 := by
  exact ⟨[],rfl,good_nil,Matrix.one_mul _,le_rfl⟩

omit [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem Stored.mul (h : Stored W L s) (R : Matrix B E ℂ) : Stored (W*R) L s := by
  obtain ⟨F,hf,hg,e,hb⟩ := h
  exact ⟨F,hf,hg,by rw [←Matrix.mul_assoc,e],hb⟩

omit [Fintype B] [DecidableEq B] in
theorem Stored.append (h : Stored W L s) (g : Stored W J k) : Stored W (L++J) (s+k) := by
  obtain ⟨F,hf,hg,e,hb⟩ := h
  obtain ⟨G,hj,hn,b,ht⟩ := g
  exact ⟨F++G,by rw [shape_append,hf,hj],(good_append ..).mpr ⟨hg,hn⟩,
    by rw [product_append,Matrix.mul_assoc,b,e],by rw [levy_append];exact add_le_add hb ht⟩

omit [Fintype B] [DecidableEq B] in
theorem Stored.single {Q : Op P.L} (h : Projection Q)
    (hw : P.inc Q * W = W) (ht : Q.trace.re ≤ exp k)
    (hk : 0 ≤ k) (hu : 0 < u) (hu' : u ≤ 1) :
    Stored W [fixed P u] (u*(k+1)) := by
  obtain ⟨C,hc,he,hb⟩ := h.fill ht hk hu hu'
  refine ⟨[⟨fixed P u,C⟩],rfl,(good_cons ..).mpr ⟨hc,good_nil⟩,?_,?_⟩
  · rw [product_cons,product_nil,mul_one]
    change P.inc C * W = W
    conv_lhs => rhs;rw [←hw]
    rw [←Matrix.mul_assoc,←map_mul,he,hw]
  · rw [levy_cons,levy_nil,add_zero];exact hb

omit [DecidableEq B] in
theorem Stored.upper [Nonempty A] (h : Stored W L s)
    (hw : gram W ≤ (exp b:ℂ) • (1:Op A)) :
    ∃ X Z : Op A, ∃ F, X.PosDef ∧ gram W ≤ X ∧ Represents L X F Z ∧
      levy F 0 + log ‖Z‖ / 2 ≤ s + b/2 := by
  obtain ⟨F,hf,hg,e,hb⟩ := h
  let Z := (exp b:ℂ) • (1:Op A)
  have hz : Z.PosDef := posDef_smul_real PosDef.one (exp_pos b)
  refine ⟨push (product F) Z,Z,F,push_pd hz hg.unit,?_,⟨hf,hg,hz,rfl⟩,?_⟩
  · have he := sandwich_left hw (product F)
    rwa [←gram_rotate,e] at he
  · unfold Z
    rw [norm_smul,Complex.norm_real,norm_of_nonneg (exp_pos b).le,norm_one,mul_one,log_exp]
    exact add_le_add hb le_rfl

theorem final_nested (h : Growing (I++T)) (w : ℝ) : Nested (moved w I ++ waiting w T) := by
  rw [Growing,List.pairwise_append] at h
  rw [Nested,List.pairwise_append,moved,waiting,List.pairwise_map,List.pairwise_map]
  refine ⟨h.1.imp (fun p => p.1),h.2.1.imp (fun p => p.2),?_⟩
  intro d hd e he
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hd
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp he
  exact (h.2.2 D hD E hE).1.trans E.sub

theorem compare [Nonempty A] {σ : State P.L} (hp : σ.Faithful)
    (h : Growing (I++T)) (he : ∀ D ∈ I, entropyCondition (P.inc (σ.eval log)) D)
    (hk : Budget (I++T) (P.inc (σ.eval log)) K) (hK : 0 ≤ K) (hw : 0 < w) (hb : w ≤ 1/2)
    (hl : I.length*w = 1/2) (hv : gram V = ρ.mat) (hn : matHsNorm V = 1)
    (hi : Stored W (waiting w (I++T)) s) (hd : gram W ≤ (exp b:ℂ) • (1:Op A))
    (hr : Reading ρ ε (moved w I ++ waiting w T) k) (hε : 0 ≤ ε)
    (ha : matHsNorm (V - P.inc (σ.eval sqrt)*W) + ((I++T).length:ℝ)*ε ≤ 1/2) :
    k ≤ s + b/2 + 8*K*w^2 + log 2 := by
  obtain ⟨X,Z,F,hx,hg,hf,ht⟩ := hi.upper hd
  obtain ⟨G,Y,e,bound⟩ := spread _ hp h hx he hk hK hw hb hl hf
  have hu : gram (P.inc (σ.eval sqrt)*W) ≤ push (P.inc (σ.eval sqrt)) X := by
    rw [gram_rotate]; exact sandwich_left hg _
  have r := hr.lower e (final_nested h _) hv hn hu hε
    (by simpa only [moved,waiting,List.length_append,List.length_map] using ha)
  linarith only [ht,bound,r]

end ThermalSeparability.Typical
