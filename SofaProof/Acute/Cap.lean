import SofaProof.Acute.Hallway
import Sofa.Cap
import Sofa.CapThm
import Sofa.Mirror

/-!
# Sofas in standard position, monotone sofas, caps and niches (Chapter 5)

## Main definitions

* `Pθ θ ω`: the fixed region `P` (Section 5.1): the strip `{0 ≤ y ≤ 1}` for a full turn, the
  rhombus `P_ε = {0 ≤ y ≤ 1} ∩ {0 ≤ p · n_ε ≤ 1}` for `ω < θ`, with `n_ε = u_{α(ω)}`.
* `fanθ θ ω`: the fan `Υ = {y ≥ 0} ∩ {p · n_ε ≥ 0}` (Section 5.1).
* `capJ θ ω = α([0, ω]) ∪ β([0, ω])`, the set `J` of cap normals (Section 5.2), and
  `capN θ ω = J ∪ {α(ω) + π, 3π/2}`.
* `IsStdSofa θ ω S`: a sofa rotating by `ω` in standard position (Definition 5.2.1).
* `monoHull θ ω S = I(S)` and `capOf θ ω S = C(S)` (Definition 5.2.2);
  `IsMonotoneSofaθ θ ω T` (a set of the form `I(S)`).
* `IsCapθ θ ω K`: an ω-cap (Definition 5.3.1), in Baek's form: the fields are the printed
  definition together with Lemma 5.3.2(a), (b) (`h(3π/2) = 0`, `h(α(ω) + π) = 0`), and the
  intersection is taken over `capN`. `isCapθ_iff` proves that this is the printed definition.
* `nicheθ θ ω K = N(K)` and `areaθ θ ω K = A(K) = |K| − |N(K)|` (Definition 5.3.5).
* `upperBdryθ θ ω K = δK` (Definition 5.4.1).
* `mirrorθ θ ω = R`, the reflection exchanging the two strip normals (Section 5.1).

## Main statements

* `isCapθ_iff`: `IsCapθ` is the printed Definition 5.3.1 (both forms of its intersection).
* Reduction to sofa-formal at `θ = π/2`: `Pθ_pi_div_two`, `fanθ_pi_div_two`,
  `capJ_pi_div_two`, `capN_pi_div_two`, `isCapθ_pi_div_two_iff`, `nicheθ_pi_div_two`,
  `areaθ_pi_div_two`, `monoHull_pi_div_two`, `capOf_pi_div_two`, `mirrorθ_pi_div_two`,
  `upperBdryθ_pi_div_two`, `isStdSofa_pi_div_two_of_isSofaWithAngle`,
  `IsMonotoneSofa.isMonotoneSofaθ_pi_div_two`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

/-! ## Definitions -/

/-- The fixed region `P` (Section 5.1): `{0 ≤ y ≤ 1} ∩ {0 ≤ p · n_ε ≤ 1}`, `n_ε = u_{α(ω)}`.
For a full turn `n_ε = (0, 1)` and `P` is the strip (`Pθ_self`). -/
def Pθ (θ ω : ℝ) : Set ℝ² := Hstrip ∩ {p | 0 ≤ ⟪p, u (al θ ω)⟫ ∧ ⟪p, u (al θ ω)⟫ ≤ 1}

/-- The fan `Υ = {y ≥ 0} ∩ {p · n_ε ≥ 0}` (Section 5.1). -/
def fanθ (θ ω : ℝ) : Set ℝ² := {p | 0 ≤ p 1 ∧ 0 ≤ ⟪p, u (al θ ω)⟫}

/-- The cap normals `J = α([0, ω]) ∪ β([0, ω])` (Section 5.2). -/
def capJ (θ ω : ℝ) : Set ℝ := al θ '' Icc 0 ω ∪ be '' Icc 0 ω

/-- `N = J ∪ {α(ω) + π, 3π/2}`: the normals of all supporting half-planes of a cap
(Lemma 5.3.2(c); the two lower normals are those of the fan). -/
def capN (θ ω : ℝ) : Set ℝ := capJ θ ω ∪ {al θ ω + π, 3 * π / 2}

/-- **Definition 5.2.1.** A sofa rotating by `ω` in standard position: a compact connected set
`S ⊆ P` with `h_S(π/2) = 1` and `h_S(π/2 − ε) = 1` (the latter is the former when `ω = θ`),
such that for every `t ∈ [0, ω]`, `S` is contained in some hallway with outer normals
`u_α(t)`, `u_β(t)`. -/
structure IsStdSofa (θ ω : ℝ) (S : Set ℝ²) : Prop where
  isCompact : IsCompact S
  isConnected : IsConnected S
  subset : S ⊆ Pθ θ ω
  supp_top : supportFn S (π / 2) = 1
  supp_end : supportFn S (al θ ω) = 1
  fits : ∀ t ∈ Icc 0 ω, ∃ y, S ⊆ hallAt θ t y

/-- **Definition 5.2.2.** `I(S) = P ∩ ⋂_{t ∈ [0, ω]} L_S(t)`. -/
def monoHull (θ ω : ℝ) (S : Set ℝ²) : Set ℝ² := Pθ θ ω ∩ ⋂ t ∈ Icc 0 ω, suppHall θ S t

/-- **Definition 5.2.2.** `C(S) = P ∩ ⋂_{t ∈ [0, ω]} Q⁺_S(t)`, the cap of `S`. -/
def capOf (θ ω : ℝ) (S : Set ℝ²) : Set ℝ² := Pθ θ ω ∩ ⋂ t ∈ Icc 0 ω, QplusSθ θ S t

/-- **Definition 5.2.2.** A monotone sofa is a set of the form `I(S)`. -/
def IsMonotoneSofaθ (θ ω : ℝ) (T : Set ℝ²) : Prop := ∃ S, IsStdSofa θ ω S ∧ T = monoHull θ ω S

/-- **Definition 5.3.1** (ω-caps), in Baek's form (sofa-formal's `IsCap`): a convex body with
the two upper supports one, the two lower supports zero (Lemma 5.3.2(a), (b)), cut out by its
supporting half-planes with normals in `N = J ∪ {α(ω) + π, 3π/2}`. By `isCapθ_iff` this is the
printed definition: a convex body `K ⊆ P` with `h_K(π/2) = 1`, `h_K(π/2 − ε) = 1` and
`K = P ∩ ⋂_{φ ∈ J} H_K(φ)`. -/
structure IsCapθ (θ ω : ℝ) (K : Set ℝ²) : Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  nonempty : K.Nonempty
  supp_end : supportFn K (al θ ω) = 1
  supp_top : supportFn K (π / 2) = 1
  supp_end_pi : supportFn K (al θ ω + π) = 0
  supp_floor : supportFn K (3 * π / 2) = 0
  eq_iInter : K = ⋂ φ ∈ capN θ ω, hpLe φ (supportFn K φ)

/-- **Definition 5.3.5.** The niche `N(K) = Υ ∩ ⋃_{t ∈ (0, ω)} W_K(t)`. -/
def nicheθ (θ ω : ℝ) (K : Set ℝ²) : Set ℝ² := fanθ θ ω ∩ ⋃ t ∈ Ioo 0 ω, wedgeS θ K t

/-- **Definition 5.3.5.** The sofa area functional `A(K) = |K| − |N(K)|`. -/
def areaθ (θ ω : ℝ) (K : Set ℝ²) : ℝ := (volume K).toReal - (volume (nicheθ θ ω K)).toReal

/-- **Definition 5.4.1.** The upper boundary `δK = ⋃_{φ ∈ [α(0), β(ω)]} e_K(φ)`. -/
def upperBdryθ (θ ω : ℝ) (K : Set ℝ²) : Set ℝ² := ⋃ φ ∈ Icc (al θ 0) (be ω), edge K φ

/-- The reflection `R` in the line of direction `π/2 − ε/2` (Section 5.1). It satisfies
`R u_φ = u_{π − ε − φ}` (`inner_mirrorθ_u`), so it exchanges `α(t)` and `β(ω − t)`. It is
sofa-formal's `mirror` at `α(ω) = π/2 − ε`, since `π − ε = α(ω) + π/2`. -/
def mirrorθ (θ ω : ℝ) : ℝ² → ℝ² := Sofa.mirror (al θ ω)

variable {θ ω : ℝ} {S K : Set ℝ²}

/-! ## Basic facts -/

theorem mem_Pθ_iff {p : ℝ²} :
    p ∈ Pθ θ ω ↔ (0 ≤ p 1 ∧ p 1 ≤ 1) ∧ 0 ≤ ⟪p, u (al θ ω)⟫ ∧ ⟪p, u (al θ ω)⟫ ≤ 1 := Iff.rfl

theorem isClosed_Pθ (θ ω : ℝ) : IsClosed (Pθ θ ω) :=
  isClosed_Hstrip.inter ((isClosed_le continuous_const (continuous_inner_u _)).inter
    (isClosed_le (continuous_inner_u _) continuous_const))

theorem convex_Pθ (θ ω : ℝ) : Convex ℝ (Pθ θ ω) := by
  have : {p : ℝ² | 0 ≤ ⟪p, u (al θ ω)⟫ ∧ ⟪p, u (al θ ω)⟫ ≤ 1} = hpGe (al θ ω) 0 ∩
      hpLe (al θ ω) 1 := by ext p; simp [hpGe, hpLe]
  exact convex_Hstrip.inter (this ▸ (convex_hpGe _ _).inter (convex_hpLe _ _))

theorem Pθ_subset_fanθ (θ ω : ℝ) : Pθ θ ω ⊆ fanθ θ ω := fun _ hp => ⟨hp.1.1, hp.2.1⟩

theorem fanθ_eq (θ ω : ℝ) : fanθ θ ω = hpGe (π / 2) 0 ∩ hpGe (al θ ω) 0 := by
  ext p; simp [fanθ, hpGe, inner_u_pi_div_two]

theorem isClosed_fanθ (θ ω : ℝ) : IsClosed (fanθ θ ω) := by
  rw [fanθ_eq]; exact (isClosed_hpGe _ _).inter (isClosed_hpGe _ _)

theorem convex_fanθ (θ ω : ℝ) : Convex ℝ (fanθ θ ω) := by
  rw [fanθ_eq]; exact (convex_hpGe _ _).inter (convex_hpGe _ _)

/-- `P = P_{α(ω)}` is sofa-formal's parallelogram `para` at the angle `α(ω)`. -/
theorem Pθ_eq_para (θ ω : ℝ) : Pθ θ ω = para (al θ ω) := by
  simp [Pθ, para, Vstrip]

/-- At a full turn, `P` is the strip `{0 ≤ y ≤ 1}`. -/
@[simp] theorem Pθ_self (θ : ℝ) : Pθ θ θ = Hstrip := by
  ext p
  simp only [Pθ, al_self, inner_u_pi_div_two, mem_inter_iff, mem_ofPred_eq, Hstrip]
  tauto

/-- At a full turn, `Υ` is the upper half-plane `{y ≥ 0}`. -/
@[simp] theorem fanθ_self (θ : ℝ) : fanθ θ θ = {p | 0 ≤ p 1} := by
  ext p; simp [fanθ, inner_u_pi_div_two]

theorem al_mem_capJ {t : ℝ} (ht : t ∈ Icc 0 ω) : al θ t ∈ capJ θ ω :=
  Or.inl (mem_image_of_mem _ ht)

theorem be_mem_capJ {t : ℝ} (ht : t ∈ Icc 0 ω) : be t ∈ capJ θ ω :=
  Or.inr (mem_image_of_mem _ ht)

theorem pi_div_two_mem_capJ (hω : 0 ≤ ω) : π / 2 ∈ capJ θ ω := by
  rw [← be_zero]; exact be_mem_capJ ⟨le_rfl, hω⟩

theorem capJ_subset_capN : capJ θ ω ⊆ capN θ ω := subset_union_left

/-- Both forms of the intersection in Definition 5.3.1 agree:
`⋂_{t ∈ [0, ω]} Q⁺_K(t) = ⋂_{φ ∈ J} H_K(φ)`. -/
theorem iInter_QplusSθ_eq (θ ω : ℝ) (K : Set ℝ²) :
    ⋂ t ∈ Icc 0 ω, QplusSθ θ K t = ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn K φ) := by
  ext p
  simp only [mem_iInter₂, capJ, mem_union, mem_image, QplusSθ, mem_inter_iff]
  constructor
  · rintro h φ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [(h t ht).1, (h t ht).2]
  · intro h t ht
    exact ⟨h _ (Or.inl ⟨t, ht, rfl⟩), h _ (Or.inr ⟨t, ht, rfl⟩)⟩

theorem capOf_eq (θ ω : ℝ) (S : Set ℝ²) :
    capOf θ ω S = Pθ θ ω ∩ ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn S φ) := by
  rw [capOf, iInter_QplusSθ_eq]

theorem inner_u_three_pi_div_two (p : ℝ²) : ⟪p, u (3 * π / 2)⟫ = -p 1 := by
  rw [u_three_pi_div_two, inner_neg_right, inner_u_pi_div_two]

theorem inner_u_add_pi (p : ℝ²) (φ : ℝ) : ⟪p, u (φ + π)⟫ = -⟪p, u φ⟫ := by
  rw [u_add_pi, inner_neg_right]

/-- `sin φ ≥ 0` for every cap normal `φ ∈ J`. -/
theorem Setup.sin_nonneg_of_mem_capJ (h : Setup θ ω) {φ : ℝ} (hφ : φ ∈ capJ θ ω) :
    0 ≤ sin φ := by
  rcases hφ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨-, h0, h1⟩ := h.al_mem ht
    exact sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [h.ω_le])
  · obtain ⟨-, h0, h1⟩ := h.be_mem ht
    exact sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [h.ω_le])

namespace IsCapθ

theorem subset_Pθ (hK : IsCapθ θ ω K) : K ⊆ Pθ θ ω := by
  intro p hp
  have h1 := le_supportFn hK.isCompact hp (π / 2)
  have h2 := le_supportFn hK.isCompact hp (3 * π / 2)
  have h3 := le_supportFn hK.isCompact hp (al θ ω)
  have h4 := le_supportFn hK.isCompact hp (al θ ω + π)
  rw [hK.supp_top, inner_u_pi_div_two] at h1
  rw [hK.supp_floor, inner_u_three_pi_div_two] at h2
  rw [hK.supp_end] at h3
  rw [hK.supp_end_pi, inner_u_add_pi] at h4
  exact ⟨⟨by linarith, h1⟩, by linarith, h3⟩

theorem isClosed (hK : IsCapθ θ ω K) : IsClosed K := hK.isCompact.isClosed

theorem subset_fanθ (hK : IsCapθ θ ω K) : K ⊆ fanθ θ ω :=
  hK.subset_Pθ.trans (Pθ_subset_fanθ θ ω)

end IsCapθ

/-! ## The printed Definition 5.3.1 -/

/-- A point of `P ∩ ⋂_{φ ∈ J} H(φ)` (for any heights) satisfies the two lower bounds of `N`
with height zero. -/
theorem mem_iInter_capN_of_mem {p : ℝ²} {h : ℝ → ℝ} (hp : p ∈ Pθ θ ω)
    (hJ : ∀ φ ∈ capJ θ ω, ⟪p, u φ⟫ ≤ h φ) (h0 : h (al θ ω + π) = 0) (h1 : h (3 * π / 2) = 0) :
    ∀ φ ∈ capN θ ω, ⟪p, u φ⟫ ≤ h φ := by
  rintro φ (hφ | hφ)
  · exact hJ φ hφ
  · rcases hφ with rfl | hφ
    · rw [h0, inner_u_add_pi]; linarith [hp.2.1]
    · rw [mem_singleton_iff] at hφ; subst hφ
      rw [h1, inner_u_three_pi_div_two]; linarith [hp.1.1]

/-- Lemma 5.3.2(b): for a partial turn the origin `O` lies in the cap. -/
theorem zero_mem_of_partial (hs : Setup θ ω) (hKc : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ Pθ θ ω) (htop : supportFn K (π / 2) = 1) (hend : supportFn K (al θ ω) = 1)
    (heq : K = Pθ θ ω ∩ ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn K φ))
    (hlt : ω < θ) : (0 : ℝ²) ∈ K := by
  have hmem : ∀ z : ℝ², z ∈ Pθ θ ω → (∀ φ ∈ capJ θ ω, ⟪z, u φ⟫ ≤ supportFn K φ) → z ∈ K := by
    intro z hz hJ
    rw [heq]
    exact ⟨hz, mem_iInter₂.2 fun φ hφ => hJ φ hφ⟩
  obtain ⟨p, hpK, hp1⟩ := exists_supportFn_eq hKc hne (π / 2)
  rw [htop, inner_u_pi_div_two] at hp1
  obtain ⟨q, hqK, hq1⟩ := exists_supportFn_eq hKc hne (al θ ω)
  rw [hend] at hq1
  have hε0 : 0 < θ - ω := by linarith
  have hε1 : θ - ω < π / 2 := by linarith [hs.θ_le, hs.ω_pos]
  have hsε : 0 < sin (θ - ω) := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hcε : 0 ≤ cos (θ - ω) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε1.le⟩
  have hcε1 : cos (θ - ω) ≤ 1 := cos_le_one _
  have hO : (0 : ℝ²) ∈ K := by
    refine hmem 0 ⟨⟨by simp, by simp⟩, by simp, by simp⟩ fun φ hφ => ?_
    rw [inner_zero_left]
    rcases hφ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · -- the point `q` on the upper end edge has nonnegative coordinates
      refine le_trans ?_ (le_supportFn hKc hqK _)
      have hqP := hsub hqK
      rw [inner_u_al] at hq1 ⊢
      have hq0 : 0 ≤ q 0 := by
        by_contra hneg
        push Not at hneg
        nlinarith [hqP.1.2, mul_neg_of_neg_of_pos hneg hsε]
      have hθt0 : 0 ≤ θ - t := by linarith [ht.2]
      have hθt1 : θ - t ≤ π / 2 := by linarith [ht.1, hs.θ_le]
      have := sin_nonneg_of_nonneg_of_le_pi hθt0 (by linarith [pi_pos])
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθt1⟩
      nlinarith [hqP.1.1]
    · -- the top point `p` lies left of `C`
      refine le_trans ?_ (le_supportFn hKc hpK _)
      have hpP := hsub hpK
      have hp2 := hpP.2.2
      rw [inner_u_al, hp1] at hp2
      rw [inner_u_be, hp1]
      have ht0 := ht.1
      have ht1 : t + (θ - ω) ≤ π / 2 := by linarith [ht.2, hs.θ_le]
      have hsin : sin t ≤ sin (t + (θ - ω)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht1 (by linarith)
      have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
      rw [sin_add] at hsin
      have : 0 ≤ (-(p 0 * sin t) + 1 * cos t) * sin (θ - ω) := by
        nlinarith [mul_le_mul_of_nonneg_right hp2 hst]
      exact nonneg_of_mul_nonneg_left this hsε
  exact hO

/-- The key step of Lemma 5.3.2(a), (b): a convex body as in the printed Definition 5.3.1 meets
the floor and the end line `ℓ_ε`. For a full turn, drop a top point by one; for a partial turn,
the origin `O` satisfies every defining inequality. -/
theorem exists_floor_end_points (hs : Setup θ ω) (hKc : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ Pθ θ ω) (htop : supportFn K (π / 2) = 1) (hend : supportFn K (al θ ω) = 1)
    (heq : K = Pθ θ ω ∩ ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn K φ)) :
    (∃ p ∈ K, p 1 = 0) ∧ ∃ p ∈ K, ⟪p, u (al θ ω)⟫ = 0 := by
  have hmem : ∀ z : ℝ², z ∈ Pθ θ ω → (∀ φ ∈ capJ θ ω, ⟪z, u φ⟫ ≤ supportFn K φ) → z ∈ K := by
    intro z hz hJ
    rw [heq]
    exact ⟨hz, mem_iInter₂.2 fun φ hφ => hJ φ hφ⟩
  obtain ⟨p, hpK, hp1⟩ := exists_supportFn_eq hKc hne (π / 2)
  rw [htop, inner_u_pi_div_two] at hp1
  rcases hs.ω_le.lt_or_eq with hlt | heqω
  · -- partial turn: `O ∈ K`
    have hO := zero_mem_of_partial hs hKc hne hsub htop hend heq hlt
    exact ⟨⟨0, hO, by simp⟩, ⟨0, hO, by simp⟩⟩
  · -- full turn: drop the top point by one
    subst heqω
    set z : ℝ² := p - !₂[0, 1] with hz
    have hz1 : z 1 = 0 := by simp [hz, hp1]
    have hzK : z ∈ K := by
      refine hmem z ⟨⟨by rw [hz1], by rw [hz1]; norm_num⟩, ?_⟩ fun φ hφ => ?_
      · simp only [mem_ofPred_eq, al_self, inner_u_pi_div_two, hz1]; norm_num
      · rw [hz, inner_sub_left]
        have : ⟪(!₂[0, 1] : ℝ²), u φ⟫ = sin φ := by rw [inner_eq]; simp
        rw [this]
        linarith [le_supportFn hKc hpK φ, hs.sin_nonneg_of_mem_capJ hφ]
    exact ⟨⟨z, hzK, hz1⟩, ⟨z, hzK, by rw [al_self, inner_u_pi_div_two, hz1]⟩⟩

/-- **`IsCapθ` is the printed Definition 5.3.1**: a convex body `K ⊆ P` with `h_K(π/2) = 1`
and `h_K(π/2 − ε) = 1` such that `K = P ∩ ⋂_{φ ∈ J} H_K(φ)`. The fields `supp_floor` and
`supp_end_pi` are Lemma 5.3.2(a), (b). -/
theorem isCapθ_iff (hs : Setup θ ω) :
    IsCapθ θ ω K ↔ Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧ K ⊆ Pθ θ ω ∧
      supportFn K (π / 2) = 1 ∧ supportFn K (al θ ω) = 1 ∧
      K = Pθ θ ω ∩ ⋂ φ ∈ capJ θ ω, hpLe φ (supportFn K φ) := by
  constructor
  · intro hK
    refine ⟨hK.convex, hK.isCompact, hK.nonempty, hK.subset_Pθ, hK.supp_top, hK.supp_end, ?_⟩
    apply Subset.antisymm
    · exact subset_inter hK.subset_Pθ (subset_iInter₂ fun φ _ =>
        subset_hpLe_supportFn hK.isCompact φ)
    · rintro p ⟨hpP, hpJ⟩
      rw [hK.eq_iInter]
      exact mem_iInter₂.2 (mem_iInter_capN_of_mem hpP (fun φ hφ => mem_iInter₂.1 hpJ φ hφ)
        hK.supp_end_pi hK.supp_floor)
  · rintro ⟨hconv, hKc, hne, hsub, htop, hend, heq⟩
    obtain ⟨⟨p, hpK, hp1⟩, ⟨q, hqK, hq1⟩⟩ :=
      exists_floor_end_points hs hKc hne hsub htop hend heq
    have hfloor : supportFn K (3 * π / 2) = 0 := by
      apply le_antisymm
      · rw [supportFn_le_iff hKc hne]
        intro z hz
        rw [inner_u_three_pi_div_two]; linarith [(hsub hz).1.1]
      · have := le_supportFn hKc hpK (3 * π / 2)
        rwa [inner_u_three_pi_div_two, hp1, neg_zero] at this
    have hendpi : supportFn K (al θ ω + π) = 0 := by
      apply le_antisymm
      · rw [supportFn_le_iff hKc hne]
        intro z hz
        rw [inner_u_add_pi]; linarith [(hsub hz).2.1]
      · have := le_supportFn hKc hqK (al θ ω + π)
        rwa [inner_u_add_pi, hq1, neg_zero] at this
    refine ⟨hconv, hKc, hne, hend, htop, hendpi, hfloor, ?_⟩
    apply Subset.antisymm
    · exact subset_iInter₂ fun φ _ => subset_hpLe_supportFn hKc φ
    · intro z hz
      have hz' := mem_iInter₂.1 hz
      rw [heq]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, mem_iInter₂.2 fun φ hφ => hz' φ (capJ_subset_capN hφ)⟩
      · have := hz' (3 * π / 2) (Or.inr (by simp))
        simp only [hpLe, mem_ofPred_eq, hfloor, inner_u_three_pi_div_two] at this; linarith
      · have := hz' (π / 2) (capJ_subset_capN (pi_div_two_mem_capJ hs.ω_pos.le))
        simpa only [hpLe, mem_ofPred_eq, htop, inner_u_pi_div_two] using this
      · have := hz' (al θ ω + π) (Or.inr (by simp))
        simp only [hpLe, mem_ofPred_eq, hendpi, inner_u_add_pi] at this; linarith
      · have := hz' (al θ ω) (capJ_subset_capN (al_mem_capJ ⟨hs.ω_pos.le, le_rfl⟩))
        simpa only [hpLe, mem_ofPred_eq, hend] using this

/-- **Lemma 5.3.2(b)**: for a partial turn, `O ∈ K`. -/
theorem IsCapθ.zero_mem (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) :
    (0 : ℝ²) ∈ K := by
  obtain ⟨-, hKc, hne, hsub, htop, hend, heq⟩ := (isCapθ_iff hs).1 hK
  exact zero_mem_of_partial hs hKc hne hsub htop hend heq hlt

/-! ## Reduction to sofa-formal at `θ = π/2` -/

theorem Pθ_pi_div_two (ω : ℝ) : Pθ (π / 2) ω = para ω := by
  simp [Pθ, para, Vstrip]

theorem fanθ_pi_div_two (ω : ℝ) : fanθ (π / 2) ω = fan ω := by
  simp [fanθ, fan]

theorem capJ_pi_div_two (ω : ℝ) : capJ (π / 2) ω = Jω ω := by
  rw [capJ, Jω, al_pi_div_two_eq, image_id]
  congr 1
  have : be = fun x => x + π / 2 := rfl
  rw [this, image_add_const_Icc, zero_add]

theorem capN_pi_div_two (ω : ℝ) : capN (π / 2) ω = capAngles ω := by
  rw [capN, capAngles, capJ_pi_div_two, al_pi_div_two]

theorem isCapθ_pi_div_two_iff : IsCapθ (π / 2) ω K ↔ IsCap K ω := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [al_pi_div_two] at h4 h6
    rw [capN_pi_div_two] at h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h2, h3, ?_, h5, ?_, h7, ?_⟩
    · rwa [al_pi_div_two]
    · rwa [al_pi_div_two]
    · rwa [capN_pi_div_two]

theorem nicheθ_pi_div_two (ω : ℝ) (K : Set ℝ²) : nicheθ (π / 2) ω K = niche K ω := by
  simp only [nicheθ, niche, fanθ_pi_div_two, wedgeS_pi_div_two]

theorem areaθ_pi_div_two (ω : ℝ) (K : Set ℝ²) : areaθ (π / 2) ω K = sofaArea K ω := by
  rw [areaθ, sofaArea, nicheθ_pi_div_two]

theorem monoHull_pi_div_two (ω : ℝ) (S : Set ℝ²) : monoHull (π / 2) ω S = Imono S ω := by
  simp only [monoHull, Imono, Pθ_pi_div_two, suppHall_pi_div_two]

theorem capOf_pi_div_two (ω : ℝ) (S : Set ℝ²) : capOf (π / 2) ω S = Ccap S ω := by
  simp only [capOf, Ccap, Pθ_pi_div_two, QplusSθ_pi_div_two]

theorem mirrorθ_pi_div_two (ω : ℝ) : mirrorθ (π / 2) ω = mirror ω := by
  rw [mirrorθ, al_pi_div_two]

theorem upperBdryθ_pi_div_two (ω : ℝ) (K : Set ℝ²) :
    upperBdryθ (π / 2) ω K = ⋃ φ ∈ Icc 0 (ω + π / 2), edge K φ := by
  simp only [upperBdryθ, al_pi_div_two, be]

/-- `R u_φ = u_{π − ε − φ}` (Section 5.1). -/
theorem inner_mirrorθ_u (θ ω φ : ℝ) (p : ℝ²) :
    ⟪mirrorθ θ ω p, u φ⟫ = ⟪p, u (π - (θ - ω) - φ)⟫ := by
  rw [mirrorθ, inner_mirror_u]
  congr 2
  simp only [al]; ring

/-- `R` exchanges `α(t)` and `β(ω − t)`. -/
theorem inner_mirrorθ_u_al (θ ω t : ℝ) (p : ℝ²) :
    ⟪mirrorθ θ ω p, u (al θ t)⟫ = ⟪p, u (be (ω - t))⟫ := by
  rw [inner_mirrorθ_u]; congr 2; simp only [al, be]; ring

theorem inner_mirrorθ_u_be (θ ω t : ℝ) (p : ℝ²) :
    ⟪mirrorθ θ ω p, u (be t)⟫ = ⟪p, u (al θ (ω - t))⟫ := by
  rw [inner_mirrorθ_u]; congr 2; simp only [al, be]; ring

/-- Baek's moving sofas with rotation angle `ω` in standard position are sofas rotating by `ω`
in standard position (Definition 5.2.1 at `θ = π/2`). -/
theorem isStdSofa_pi_div_two_of_isSofaWithAngle (h : IsSofaWithAngle S ω)
    (hstd : StdPos S ω) : IsStdSofa (π / 2) ω S := by
  obtain ⟨hP, hL⟩ := h.subset hstd
  refine ⟨h.isCompact, h.isConnected, ?_, hstd.2, ?_, fun t ht => ⟨outerC (π / 2) S t, ?_⟩⟩
  · rwa [Pθ_pi_div_two]
  · rw [al_pi_div_two]; exact hstd.1
  · rw [← suppHall_eq_hallAt (by rw [sin_pi_div_two]; exact one_ne_zero),
      suppHall_pi_div_two]
    exact hL t ht

/-- Baek's monotone sofas are monotone sofas in the sense of Definition 5.2.2 at
`θ = π/2`. -/
theorem IsMonotoneSofa.isMonotoneSofaθ_pi_div_two {T : Set ℝ²} (h : IsMonotoneSofa T ω) :
    IsMonotoneSofaθ (π / 2) ω T := by
  obtain ⟨S, hS, hstd, rfl⟩ := h
  exact ⟨S, isStdSofa_pi_div_two_of_isSofaWithAngle hS hstd, (monoHull_pi_div_two ω S).symm⟩

/-! ## Elementary facts about standard sofas, `I(S)` and `C(S)` -/

namespace IsStdSofa

theorem nonempty (h : IsStdSofa θ ω S) : S.Nonempty := h.isConnected.nonempty

theorem isClosed (h : IsStdSofa θ ω S) : IsClosed S := h.isCompact.isClosed

/-- The supporting-hallway form of `fits` (Lemma 2.4.3). -/
theorem subset_suppHall (h : IsStdSofa θ ω S) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    S ⊆ suppHall θ S t := by
  obtain ⟨y, hy⟩ := h.fits t ht
  exact Acute.subset_suppHall h.isCompact hy

/-- **Lemma 5.2.3**, first inclusions: `S ⊆ I(S) ⊆ C(S)`. -/
theorem subset_monoHull (h : IsStdSofa θ ω S) : S ⊆ monoHull θ ω S :=
  subset_inter h.subset (subset_iInter₂ fun _ ht => h.subset_suppHall ht)

end IsStdSofa

theorem monoHull_subset_capOf (θ ω : ℝ) (S : Set ℝ²) : monoHull θ ω S ⊆ capOf θ ω S :=
  inter_subset_inter_right _ (iInter₂_mono fun t _ => suppHall_subset_QplusSθ θ S t)

theorem isClosed_capOf (θ ω : ℝ) (S : Set ℝ²) : IsClosed (capOf θ ω S) :=
  (isClosed_Pθ θ ω).inter (isClosed_biInter fun _ _ =>
    (isClosed_hpLe _ _).inter (isClosed_hpLe _ _))

theorem convex_capOf (θ ω : ℝ) (S : Set ℝ²) : Convex ℝ (capOf θ ω S) :=
  (convex_Pθ θ ω).inter (convex_iInter₂ fun _ _ => (convex_hpLe _ _).inter (convex_hpLe _ _))

end AngledSofa.Acute
