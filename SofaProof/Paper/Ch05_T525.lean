import SofaProof.Acute.RotationMotion
import Sofa.Motion

/-!
# Theorem 5.2.5 (Monotonization) and the motion part of Theorem 5.5.5(a), as printed

**Definition 3.1.1** (Motions, moving sofas). A motion of a compact set `S` is a family
`g_σ(p) = R_{ϑ(σ)} p + b(σ)`, `σ ∈ [0, 1]`, with `ϑ`, `b` continuous, such that `g_σ(S) ⊂ L` for
all `σ`, `g_0(S) ⊂ L_β` and `g_1(S) ⊂ L_α`. Its net rotation is `ω = ϑ(0) − ϑ(1)`.

Here `L` is the hallway of Definition 1.1.1 translated so that its outer corner is at the origin
(`hallL`). `L_β = {p ∈ L : p · u_α(0) < −1}` and `L_α = {p ∈ L : p₂ < −1}` are the parts beyond the
inner corner (`hallLβ`, `hallLα`). `R_ϑ` is the counterclockwise rotation `Sofa.rot ϑ`, which is
Mathlib's `Orientation.rotation` by `Sofa.rot_eq_rotation`.

**Theorem 5.2.5** (Monotonization). The set `I(S)` contains `S` and is a sofa rotating by `ω` in
standard position. It admits a motion with nondecreasing clockwise rotation.

**Theorem 5.5.5(a)**, last sentence: `S = K \ N(K)` admits a motion.

## Main statements

* `IsMotion`: Definition 3.1.1.
* `thm525_exists_motion`: every sofa rotating by `ω` in standard position has a motion of net
  rotation `ω` with `ϑ` nonincreasing, i.e. nondecreasing clockwise rotation. The motion is
  continuous on all of `ℝ`.
* `thm525`: **Theorem 5.2.5**.
* `thm555a_motion`, `thm555a_full`: **Theorem 5.5.5(a)** with its motion.

All statements assume `Setup θ ω`, i.e. `0 < ω ≤ θ ≤ π/2`, which is the setting of Chapter 5.

## Proof (as printed)

`I(S)` is compact and connected (Theorem 5.2.4, `IsStdSofa.isConnected_monoHull`), contains `S`,
and has the same support values as `S` on `J` (Lemma 5.2.3, `IsStdSofa.supportFn_monoHull`).
It lies in `L_S(t) = L_{I(S)}(t)` for every `t`. The outer corner `y_S(t)` depends continuously on
`t` (`continuous_outerC`), so `p ↦ R_{−t}(p − y_S(t))` carries the set continuously through `L`.
At the endpoints the set lies in the first arm of `L_S(0)` and the second arm of `L_S(ω)`. Slides
along these arms give the strict end conditions. The motion is in three phases,
`σ ∈ [0, 1/3]` (slide in along the first arm), `[1/3, 2/3]` (turn) and `[2/3, 1]` (slide out
along the second arm).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {S T : Set ℝ²}

/-! ## Definition 3.1.1 -/

/-- The hallway `L` of Section 3.1: the specification's hallway translated so that its outer
corner `(tan(θ/2), 1)` is at the origin. -/
def hallL (θ : ℝ) : Set ℝ² := (fun p => p - y0 θ) '' hallway θ

/-- `L_β = {p ∈ L : p · u_α(0) < −1}`, the part of the first arm beyond the inner corner. -/
def hallLβ (θ : ℝ) : Set ℝ² := {p | p ∈ hallL θ ∧ ⟪p, u (al θ 0)⟫ < -1}

/-- `L_α = {p ∈ L : p₂ < −1}`, the part of the second arm beyond the inner corner. -/
def hallLα (θ : ℝ) : Set ℝ² := {p | p ∈ hallL θ ∧ p 1 < -1}

/-- **Definition 3.1.1.** `g_σ(p) = R_{ϑ(σ)} p + b(σ)`, `σ ∈ [0, 1]`, is a motion of `S`: `ϑ` and
`b` are continuous on `[0, 1]`, `g_σ(S) ⊂ L` for all `σ`, `g_0(S) ⊂ L_β` and `g_1(S) ⊂ L_α`.
Its net rotation is `ϑ(0) − ϑ(1)`. -/
structure IsMotion (θ : ℝ) (S : Set ℝ²) (ϑ : ℝ → ℝ) (b : ℝ → ℝ²) : Prop where
  continuousOn_angle : ContinuousOn ϑ (Icc 0 1)
  continuousOn_shift : ContinuousOn b (Icc 0 1)
  subset : ∀ σ ∈ Icc (0 : ℝ) 1, (fun p => rot (ϑ σ) p + b σ) '' S ⊆ hallL θ
  start : (fun p => rot (ϑ 0) p + b 0) '' S ⊆ hallLβ θ
  finish : (fun p => rot (ϑ 1) p + b 1) '' S ⊆ hallLα θ

theorem hallL_eq (hθ : sin θ ≠ 0) : hallL θ = hallAt θ 0 0 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hallway_eq_hallAt hθ, mem_hallAt_iff_sub] at hp
    rw [mem_hallAt_iff_sub, sub_zero]
    exact hp
  · intro hz
    refine ⟨z + y0 θ, ?_, by simp⟩
    rw [mem_hallAt_iff_sub, sub_zero] at hz
    rw [hallway_eq_hallAt hθ, mem_hallAt_iff_sub, add_sub_cancel_right]
    exact hz

theorem mem_hallL_iff (hθ : sin θ ≠ 0) {z : ℝ²} :
    z ∈ hallL θ ↔ ⟪z, u (al θ 0)⟫ ≤ 0 ∧ ⟪z, u (be 0)⟫ ≤ 0 ∧
      (-1 ≤ ⟪z, u (al θ 0)⟫ ∨ -1 ≤ ⟪z, u (be 0)⟫) := by
  rw [hallL_eq hθ, mem_hallAt_iff_sub, sub_zero]

/-! ## The coordinates of a moved point -/

theorem thm525_inner_al (θ τ s₁ s₂ : ℝ) (p y : ℝ²) :
    ⟪rot (-τ) p + (-rot (-τ) y + s₁ • u π + s₂ • u (-θ)), u (al θ 0)⟫ =
      ⟪p - y, u (al θ τ)⟫ - s₁ * sin θ := by
  have e1 : al θ 0 - -τ = al θ τ := by simp only [al]; ring
  have e2 : cos (π - al θ 0) = -sin θ := by
    rw [show π - al θ 0 = θ + π / 2 by simp only [al]; ring, cos_add_pi_div_two]
  have e3 : cos (-θ - al θ 0) = 0 := by
    rw [show -θ - al θ 0 = -(π / 2) by simp only [al]; ring, cos_neg, cos_pi_div_two]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left, inner_rot_u, inner_u_u_eq_cos,
    e1, e2, e3, inner_sub_left]
  ring

theorem thm525_inner_be (θ τ s₁ s₂ : ℝ) (p y : ℝ²) :
    ⟪rot (-τ) p + (-rot (-τ) y + s₁ • u π + s₂ • u (-θ)), u (be 0)⟫ =
      ⟪p - y, u (be τ)⟫ - s₂ * sin θ := by
  have e1 : be 0 - -τ = be τ := by simp only [be]; ring
  have e2 : cos (π - be 0) = 0 := by
    rw [show π - be 0 = π / 2 by simp only [be]; ring, cos_pi_div_two]
  have e3 : cos (-θ - be 0) = -sin θ := by
    rw [show -θ - be 0 = -(θ + π / 2) by simp only [be]; ring, cos_neg, cos_add_pi_div_two]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left, inner_rot_u, inner_u_u_eq_cos,
    e1, e2, e3, inner_sub_left]
  ring

/-! ## The motion -/

/-- Every sofa rotating by `ω` in standard position admits a motion (Definition 3.1.1) of net
rotation `ω` whose angle `ϑ` is nonincreasing (nondecreasing clockwise rotation). The angle and the
shift are continuous on `ℝ`. -/
theorem thm525_exists_motion (hs : Setup θ ω) (h : IsStdSofa θ ω T) :
    ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ T ϑ b ∧ ϑ 0 - ϑ 1 = ω ∧ Antitone ϑ ∧
      Continuous ϑ ∧ Continuous b := by
  have hsθ : 0 < sin θ := hs.sin_pos
  have hθ := hsθ.ne'
  have hne := h.isConnected.nonempty
  have hω := hs.ω_pos
  have hyc : Continuous (outerC θ T) := continuous_outerC h.isCompact hne θ
  set M : ℝ := 2 / sin θ with hM
  have hMs : M * sin θ = 2 := div_mul_cancel₀ _ hθ
  have hM0 : 0 ≤ M := by positivity
  set τ : ℝ → ℝ := fun σ => ω * max 0 (min 1 (3 * σ - 1)) with hτ
  set s₁ : ℝ → ℝ := fun σ => M * max 0 (1 - 3 * σ) with hs₁
  set s₂ : ℝ → ℝ := fun σ => M * max 0 (3 * σ - 2) with hs₂
  have hτc : Continuous τ := by rw [hτ]; fun_prop
  have hs₁c : Continuous s₁ := by rw [hs₁]; fun_prop
  have hs₂c : Continuous s₂ := by rw [hs₂]; fun_prop
  set b : ℝ → ℝ² := fun σ =>
    -rot (-τ σ) (outerC θ T (τ σ)) + s₁ σ • u π + s₂ σ • u (-θ) with hb
  have hbc : Continuous b := by
    rw [hb]
    exact (((continuous_rot_apply hτc.neg (hyc.comp hτc)).neg).add
      (hs₁c.smul continuous_const)).add (hs₂c.smul continuous_const)
  -- the facts about `T` used in each phase
  have hfit : ∀ p ∈ T, ∀ t ∈ Icc 0 ω,
      ⟪p - outerC θ T t, u (al θ t)⟫ ≤ 0 ∧ ⟪p - outerC θ T t, u (be t)⟫ ≤ 0 ∧
        (-1 ≤ ⟪p - outerC θ T t, u (al θ t)⟫ ∨ -1 ≤ ⟪p - outerC θ T t, u (be t)⟫) :=
    fun p hp t ht => mem_hallAt_iff_sub.1 (h.subset_hallAt_outerC hθ ht hp)
  have hB0 : ∀ p ∈ T, -1 ≤ ⟪p - outerC θ T 0, u (be 0)⟫ := by
    intro p hp
    rw [inner_sub_left, inner_outerC_u_be hθ, be_zero, h.supp_top, inner_u_pi_div_two]
    linarith [(h.subset hp).1.1]
  have hAω : ∀ p ∈ T, -1 ≤ ⟪p - outerC θ T ω, u (al θ ω)⟫ := by
    intro p hp
    rw [inner_sub_left, inner_outerC_u_al hθ, h.supp_end]
    linarith [(h.subset hp).2.1]
  -- the three phases
  have hph1 : ∀ σ, σ ≤ 1 / 3 → τ σ = 0 ∧ s₂ σ = 0 ∧ 0 ≤ s₁ σ := by
    intro σ hσ
    refine ⟨?_, ?_, ?_⟩
    · simp only [hτ]; rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
    · simp only [hs₂]; rw [max_eq_left (by linarith), mul_zero]
    · exact mul_nonneg hM0 (le_max_left _ _)
  have hph2 : ∀ σ, 1 / 3 ≤ σ → σ ≤ 2 / 3 → τ σ ∈ Icc 0 ω ∧ s₁ σ = 0 ∧ s₂ σ = 0 := by
    intro σ h1 h2
    refine ⟨⟨mul_nonneg hω.le (le_max_left _ _), ?_⟩, ?_, ?_⟩
    · simp only [hτ]
      exact mul_le_of_le_one_right hω.le (max_le zero_le_one (min_le_left _ _))
    · simp only [hs₁]; rw [max_eq_left (by linarith), mul_zero]
    · simp only [hs₂]; rw [max_eq_left (by linarith), mul_zero]
  have hph3 : ∀ σ, 2 / 3 ≤ σ → τ σ = ω ∧ s₁ σ = 0 ∧ 0 ≤ s₂ σ := by
    intro σ hσ
    refine ⟨?_, ?_, ?_⟩
    · simp only [hτ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · simp only [hs₁]; rw [max_eq_left (by linarith), mul_zero]
    · exact mul_nonneg hM0 (le_max_left _ _)
  have hmove : ∀ σ p, rot (-τ σ) p + b σ =
      rot (-τ σ) p + (-rot (-τ σ) (outerC θ T (τ σ)) + s₁ σ • u π + s₂ σ • u (-θ)) :=
    fun σ p => rfl
  refine ⟨fun σ => -τ σ, b, ⟨hτc.neg.continuousOn, hbc.continuousOn, ?_, ?_, ?_⟩, ?_, ?_,
    hτc.neg, hbc⟩
  · rintro σ ⟨hσ0, hσ1⟩ _ ⟨p, hp, rfl⟩
    beta_reduce
    rw [mem_hallL_iff hθ, hmove, thm525_inner_al, thm525_inner_be]
    rcases le_or_gt σ (1 / 3) with c1 | c1
    · obtain ⟨e1, e2, e3⟩ := hph1 σ c1
      obtain ⟨hA, hB, -⟩ := hfit p hp 0 ⟨le_rfl, hω.le⟩
      rw [e1, e2]
      have := mul_nonneg e3 hsθ.le
      exact ⟨by linarith, by linarith, Or.inr (by linarith [hB0 p hp])⟩
    rcases le_or_gt σ (2 / 3) with c2 | c2
    · obtain ⟨e1, e2, e3⟩ := hph2 σ c1.le c2
      obtain ⟨hA, hB, hor⟩ := hfit p hp (τ σ) e1
      rw [e2, e3, zero_mul, sub_zero, sub_zero]
      exact ⟨hA, hB, hor⟩
    · obtain ⟨e1, e2, e3⟩ := hph3 σ c2.le
      obtain ⟨hA, hB, -⟩ := hfit p hp ω ⟨hω.le, le_rfl⟩
      rw [e1, e2]
      have := mul_nonneg e3 hsθ.le
      exact ⟨by linarith, by linarith, Or.inl (by linarith [hAω p hp])⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e1, e2, -⟩ := hph1 0 (by norm_num)
    have e3 : s₁ 0 = M := by simp only [hs₁]; norm_num
    obtain ⟨hA, hB, -⟩ := hfit p hp 0 ⟨le_rfl, hω.le⟩
    beta_reduce
    refine ⟨?_, ?_⟩
    · rw [mem_hallL_iff hθ, hmove, thm525_inner_al, thm525_inner_be, e1, e2, e3, hMs]
      exact ⟨by linarith, by linarith, Or.inr (by linarith [hB0 p hp])⟩
    · rw [hmove, thm525_inner_al, e1, e3, hMs]
      linarith
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e1, e2, -⟩ := hph3 1 (by norm_num)
    have e3 : s₂ 1 = M := by simp only [hs₂]; norm_num
    obtain ⟨hA, hB, -⟩ := hfit p hp ω ⟨hω.le, le_rfl⟩
    beta_reduce
    refine ⟨?_, ?_⟩
    · rw [mem_hallL_iff hθ, hmove, thm525_inner_al, thm525_inner_be, e1, e2, e3, hMs]
      exact ⟨by linarith, by linarith, Or.inl (by linarith [hAω p hp])⟩
    · rw [← inner_u_pi_div_two, ← be_zero, hmove, thm525_inner_be, e1, e3, hMs]
      linarith
  · beta_reduce
    rw [(hph1 0 (by norm_num)).1, (hph3 1 (by norm_num)).1]
    ring
  · intro a c hac
    simp only [neg_le_neg_iff, hτ]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl (by linarith))) hω.le

/-! ## Theorem 5.2.5 -/

/-- `I(S)` is a sofa rotating by `ω` in standard position containing `S`. -/
theorem thm525_isStdSofa_monoHull (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    IsStdSofa θ ω (monoHull θ ω S) := by
  have hθ := hs.sin_pos.ne'
  refine ⟨isCompact_monoHull hs S, h.isConnected_monoHull hs, inter_subset_left, ?_, ?_, ?_⟩
  · rw [h.supportFn_monoHull hs (pi_div_two_mem_capJ hs.ω_pos.le)]; exact h.supp_top
  · rw [h.supportFn_monoHull hs (al_mem_capJ ⟨hs.ω_pos.le, le_rfl⟩)]; exact h.supp_end
  · intro t ht
    refine ⟨outerC θ S t, fun p hp => ?_⟩
    rw [← suppHall_eq_hallAt hθ]
    exact (mem_monoHull_iff.1 hp).2 t ht

/-- **Theorem 5.2.5** (Monotonization). For a sofa `S` rotating by `ω` in standard position,
`I(S)` contains `S`, is a sofa rotating by `ω` in standard position, and admits a motion
(Definition 3.1.1) of net rotation `ω` with nondecreasing clockwise rotation (`ϑ` nonincreasing). -/
theorem thm525 (hs : Setup θ ω) (h : IsStdSofa θ ω S) :
    S ⊆ monoHull θ ω S ∧ IsStdSofa θ ω (monoHull θ ω S) ∧
      ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ (monoHull θ ω S) ϑ b ∧ ϑ 0 - ϑ 1 = ω ∧
        Antitone ϑ := by
  have hI := thm525_isStdSofa_monoHull hs h
  obtain ⟨ϑ, b, hm, hnet, hanti, -, -⟩ := thm525_exists_motion hs hI
  exact ⟨h.subset_monoHull, hI, ϑ, b, hm, hnet, hanti⟩

/-! ## Theorem 5.5.5(a) -/

/-- **Theorem 5.5.5(a)**, last sentence: if `K` is an ω-cap with `N(K) ⊆ K`, then
`S = K \ N(K)` admits a motion of net rotation `ω` (with nondecreasing clockwise rotation). -/
theorem thm555a_motion (hs : Setup θ ω) {K : Set ℝ²} (hK : IsCapθ θ ω K)
    (hN : nicheθ θ ω K ⊆ K) :
    ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ (K \ nicheθ θ ω K) ϑ b ∧ ϑ 0 - ϑ 1 = ω ∧
      Antitone ϑ := by
  obtain ⟨hstd, -⟩ := thm555a θ ω K hs hK hN
  obtain ⟨ϑ, b, hm, hnet, hanti, -, -⟩ := thm525_exists_motion hs hstd
  exact ⟨ϑ, b, hm, hnet, hanti⟩

/-- **Theorem 5.5.5(a)**, in full: `S = K \ N(K)` is a monotone sofa rotating by `ω` in standard
position, with cap `K` and area `A(K)`, and it admits a motion. -/
theorem thm555a_full (hs : Setup θ ω) {K : Set ℝ²} (hK : IsCapθ θ ω K)
    (hN : nicheθ θ ω K ⊆ K) :
    IsStdSofa θ ω (K \ nicheθ θ ω K) ∧ IsMonotoneSofaθ θ ω (K \ nicheθ θ ω K) ∧
      capOf θ ω (K \ nicheθ θ ω K) = K ∧
      (volume (K \ nicheθ θ ω K)).toReal = areaθ θ ω K ∧
      ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ (K \ nicheθ θ ω K) ϑ b ∧ ϑ 0 - ϑ 1 = ω ∧
        Antitone ϑ := by
  obtain ⟨hstd, hcap, hmono, hvol⟩ := thm555a θ ω K hs hK hN
  exact ⟨hstd, ⟨_, hstd, hmono.symm⟩, hcap, hvol, thm555a_motion hs hK hN⟩

end AngledSofa.Paper
