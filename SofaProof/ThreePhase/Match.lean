import SofaStatement.ChallengeObtuse

/-!
# The three-phase matching equation: existence and uniqueness

This file proves Theorem 13.6.1(a) of the paper ("The three-phase family"): for every `θ` in
the analytic range `I₃` the matching equation (13.11), stated in `ThreePhaseSpec`, has exactly
one solution `t₁ ∈ (0, θ/2)`.  We prove it for every `θ ∈ (π/2, π)`
(`ThreePhaseMatch.existsUnique_of_obtuse`) and specialize to `I₃`.  At `θ = π/2` itself the
equation has no solution in `(0, θ/2)`, so the strict inequality is needed.

The argument is a variant of the proof of Theorem 13.6.1(a) in the paper, which rests on
Lemma 15.2.1 and the middle-phase formula (13.9) of Lemma 13.4.2.  Write `c = cos θ`,
`s = sin θ`, `b = 1/2 - c`, `d = -c - 1/2`, `h = θ/2 - t` and `D(h) = s C₀(h) + d S₁(h)`.

* Since `(1 + c) tan (θ/2) = s` and `sin t (g_I(t) - τ) = b cos t - 1/2 - s sin t`, the left side
  of (13.11) times `sin t` is the smooth function
  `P(t) = (b cos t - 1/2 - s sin t) D(h) - s sin t S₁(h)` (`sin_mul_Mres`).
* `D > 0` on `[0, θ/2]` (`Dm_pos`), by the identity `b D² - d (D + S₁)² = s²`, which is the
  hyperbolic identity `C₀² - κ₃² S₁² = 1` in disguise (this is the "no pole" step of
  Lemma 15.2.1).
* Existence: `P(0) = -c D(θ/2) > 0` and `P(θ/2) = -s (1 + cos (θ/2)) / 2 < 0`, so the
  intermediate value theorem applies.
* Uniqueness: at every zero of `P` in `(0, θ/2)` one has `P' < 0` (`key_alg`).  This is the
  content of `∂_u H₃ > 0` in (15.12) and the display after it, written in the variable `t`
  instead of `u`: at a zero, `s² sin t D P' = -D² w (s² cos t + d w)` with
  `w = b cos t - 1/2 > 0`.  A continuous function whose derivative is negative at each of its
  zeros has at most one zero (`eq_of_zeros`).
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology

namespace ThreePhaseMatch

/-! ## Calculus of `C₀` and `S₁` -/

lemma C₀_of_nonneg {θ : ℝ} (h : 0 ≤ kappa3Sq θ) :
    C₀ θ = fun ξ => cosh (sqrt (kappa3Sq θ) * ξ) := by
  funext ξ; simp [C₀, h]

lemma C₀_of_neg {θ : ℝ} (h : kappa3Sq θ < 0) :
    C₀ θ = fun ξ => cos (sqrt (-kappa3Sq θ) * ξ) := by
  funext ξ; simp [C₀, not_le.2 h]

lemma continuous_C₀ (θ : ℝ) : Continuous (C₀ θ) := by
  by_cases h : 0 ≤ kappa3Sq θ
  · rw [C₀_of_nonneg h]; fun_prop
  · rw [C₀_of_neg (not_le.1 h)]; fun_prop

lemma hasDerivAt_S₁ (θ ξ : ℝ) : HasDerivAt (S₁ θ) (C₀ θ ξ) ξ :=
  ((continuous_C₀ θ).integral_hasStrictDerivAt 0 ξ).hasDerivAt

lemma C₀_zero (θ : ℝ) : C₀ θ 0 = 1 := by
  unfold C₀; split_ifs <;> simp

lemma S₁_zero (θ : ℝ) : S₁ θ 0 = 0 := by
  simp [S₁]

/-- Closed form of `S₁` when `κ₃² > 0`. -/
lemma S₁_of_pos {θ : ℝ} (h : 0 < kappa3Sq θ) (ξ : ℝ) :
    S₁ θ ξ = sinh (sqrt (kappa3Sq θ) * ξ) / sqrt (kappa3Sq θ) := by
  have hk : 0 < sqrt (kappa3Sq θ) := sqrt_pos.2 h
  have hd : ∀ x ∈ uIcc (0 : ℝ) ξ, HasDerivAt (fun x => sinh (sqrt (kappa3Sq θ) * x) /
      sqrt (kappa3Sq θ)) (C₀ θ x) x := by
    intro x _
    rw [C₀_of_nonneg h.le]
    have := ((hasDerivAt_id' x).const_mul (sqrt (kappa3Sq θ))).sinh.div_const (sqrt (kappa3Sq θ))
    refine this.congr_deriv ?_
    field_simp
  rw [S₁, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_C₀ θ).intervalIntegrable _ _)]
  simp

/-- Closed form of `S₁` when `κ₃² = 0`. -/
lemma S₁_of_eq_zero {θ : ℝ} (h : kappa3Sq θ = 0) (ξ : ℝ) : S₁ θ ξ = ξ := by
  have : C₀ θ = fun _ => 1 := by rw [C₀_of_nonneg h.ge]; funext x; simp [h]
  simp [S₁, this]

/-- Closed form of `S₁` when `κ₃² < 0`. -/
lemma S₁_of_neg {θ : ℝ} (h : kappa3Sq θ < 0) (ξ : ℝ) :
    S₁ θ ξ = sin (sqrt (-kappa3Sq θ) * ξ) / sqrt (-kappa3Sq θ) := by
  have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
  have hd : ∀ x ∈ uIcc (0 : ℝ) ξ, HasDerivAt (fun x => sin (sqrt (-kappa3Sq θ) * x) /
      sqrt (-kappa3Sq θ)) (C₀ θ x) x := by
    intro x _
    rw [C₀_of_neg h]
    have := ((hasDerivAt_id' x).const_mul (sqrt (-kappa3Sq θ))).sin.div_const (sqrt (-kappa3Sq θ))
    refine this.congr_deriv ?_
    field_simp
  rw [S₁, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_C₀ θ).intervalIntegrable _ _)]
  simp

lemma hasDerivAt_C₀ (θ ξ : ℝ) : HasDerivAt (C₀ θ) (kappa3Sq θ * S₁ θ ξ) ξ := by
  rcases lt_trichotomy (kappa3Sq θ) 0 with h | h | h
  · rw [C₀_of_neg h, S₁_of_neg h]
    have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
    have := ((hasDerivAt_id' ξ).const_mul (sqrt (-kappa3Sq θ))).cos
    refine this.congr_deriv ?_
    have h2 : sqrt (-kappa3Sq θ) ^ 2 = -kappa3Sq θ := sq_sqrt (by linarith)
    field_simp
    linear_combination (-sin (sqrt (-kappa3Sq θ) * ξ)) * h2
  · have : C₀ θ = fun _ => 1 := by rw [C₀_of_nonneg h.ge]; funext x; simp [h]
    rw [this, h, zero_mul]
    exact hasDerivAt_const _ _
  · rw [C₀_of_nonneg h.le, S₁_of_pos h]
    have hk : 0 < sqrt (kappa3Sq θ) := sqrt_pos.2 h
    have := ((hasDerivAt_id' ξ).const_mul (sqrt (kappa3Sq θ))).cosh
    refine this.congr_deriv ?_
    have h2 : sqrt (kappa3Sq θ) ^ 2 = kappa3Sq θ := sq_sqrt h.le
    field_simp
    linear_combination (sinh (sqrt (kappa3Sq θ) * ξ)) * h2

/-- The hyperbolic identity `C₀² - κ₃² S₁² = 1`. -/
lemma C₀_sq_sub (θ ξ : ℝ) : C₀ θ ξ ^ 2 - kappa3Sq θ * S₁ θ ξ ^ 2 = 1 := by
  rcases lt_trichotomy (kappa3Sq θ) 0 with h | h | h
  · rw [C₀_of_neg h, S₁_of_neg h]
    have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
    have h2 : sqrt (-kappa3Sq θ) ^ 2 = -kappa3Sq θ := sq_sqrt (by linarith)
    have := sin_sq_add_cos_sq (sqrt (-kappa3Sq θ) * ξ)
    field_simp
    nlinarith
  · rw [h, C₀_of_nonneg h.ge]; simp [h]
  · rw [C₀_of_nonneg h.le, S₁_of_pos h]
    have hk : 0 < sqrt (kappa3Sq θ) := sqrt_pos.2 h
    have h2 : sqrt (kappa3Sq θ) ^ 2 = kappa3Sq θ := sq_sqrt h.le
    have := cosh_sq_sub_sinh_sq (sqrt (kappa3Sq θ) * ξ)
    field_simp
    nlinarith


/-! ## Bounds for `S₁` -/

lemma kappa3Sq_mul (θ : ℝ) (hs : sin θ ≠ 0) :
    kappa3Sq θ * sin θ ^ 2 = cos θ ^ 2 - 1 / 4 := by
  unfold kappa3Sq; field_simp

lemma neg_one_lt_kappa3Sq (θ : ℝ) (hs : sin θ ≠ 0) : -1 < kappa3Sq θ := by
  have h1 := kappa3Sq_mul θ hs
  have h2 := sin_sq_add_cos_sq θ
  have h3 : 0 < sin θ ^ 2 := by positivity
  nlinarith

lemma S₁_pos {θ ξ : ℝ} (hs : sin θ ≠ 0) (h0 : 0 < ξ) (hπ : ξ < π) : 0 < S₁ θ ξ := by
  rcases lt_trichotomy (kappa3Sq θ) 0 with h | h | h
  · rw [S₁_of_neg h]
    have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
    have hk1 : sqrt (-kappa3Sq θ) < 1 := by
      rw [sqrt_lt' one_pos]; linarith [neg_one_lt_kappa3Sq θ hs]
    apply div_pos _ hk
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith
  · rw [S₁_of_eq_zero h]; exact h0
  · rw [S₁_of_pos h]
    have hk : 0 < sqrt (kappa3Sq θ) := sqrt_pos.2 h
    exact div_pos (sinh_pos_iff.2 (by positivity)) hk

lemma S₁_nonneg {θ ξ : ℝ} (hs : sin θ ≠ 0) (h0 : 0 ≤ ξ) (hπ : ξ < π) : 0 ≤ S₁ θ ξ := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, S₁_zero]
  · exact (S₁_pos hs h hπ).le

lemma S₁_le_of_neg {θ ξ : ℝ} (h : kappa3Sq θ < 0) (h0 : 0 ≤ ξ) : S₁ θ ξ ≤ ξ := by
  rw [S₁_of_neg h]
  have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hk]
  have := sin_le (show 0 ≤ sqrt (-kappa3Sq θ) * ξ by positivity)
  linarith


lemma continuous_S₁ (θ : ℝ) : Continuous (S₁ θ) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_S₁ θ x).continuousAt

/-! ## The middle-phase denominator

With `b = 1/2 - c` and `d = -c - 1/2` (the paper's `𝖺 + 1/2` and `𝖺 - 1/2` for `𝖺 = |c|`),
`D(h) = s C₀(h) + d S₁(h)` is the denominator of `Z_*(h/s)` in Lemma 15.2.1. -/

/-- `b = |c| + 1/2` for `c ≤ 0`. -/
def bb (θ : ℝ) : ℝ := 1 / 2 - cos θ

/-- `d = |c| - 1/2` for `c ≤ 0`. -/
def dd (θ : ℝ) : ℝ := -cos θ - 1 / 2

/-- The denominator `D(h) = s C₀(h) + d S₁(h)`. -/
def Dm (θ h : ℝ) : ℝ := sin θ * C₀ θ h + dd θ * S₁ θ h

lemma continuous_Dm (θ : ℝ) : Continuous (Dm θ) := by
  unfold Dm; have := continuous_C₀ θ; have := continuous_S₁ θ; fun_prop

lemma hasDerivAt_Dm (θ h : ℝ) :
    HasDerivAt (Dm θ) (sin θ * kappa3Sq θ * S₁ θ h + dd θ * C₀ θ h) h := by
  have := ((hasDerivAt_C₀ θ h).const_mul (sin θ)).add ((hasDerivAt_S₁ θ h).const_mul (dd θ))
  exact this.congr_deriv (by ring)

/-- The identity `b D² - d (D + S₁)² = s²`. -/
lemma Dm_identity {θ : ℝ} (hs : sin θ ≠ 0) (h : ℝ) :
    bb θ * Dm θ h ^ 2 - dd θ * (Dm θ h + S₁ θ h) ^ 2 = sin θ ^ 2 := by
  have hCS := C₀_sq_sub θ h
  have hK := kappa3Sq_mul θ hs
  unfold Dm bb dd
  linear_combination sin θ ^ 2 * hCS + S₁ θ h ^ 2 * hK

lemma lt_two_pi_div_three {θ : ℝ} (hπ : θ ≤ π) (hc : -(1 / 2) < cos θ) :
    θ < 2 * π / 3 := by
  by_contra hle
  have h1 := cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ (not_lt.1 hle)
  have h2 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  linarith


lemma Dm_ne_zero {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hh : h ∈ Icc 0 (θ / 2)) :
    Dm θ h ≠ 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
  intro h0
  have hid := Dm_identity hs.ne' h
  rw [h0] at hid
  have hsc := sin_sq_add_cos_sq θ
  rcases le_or_gt (dd θ) 0 with hd | hd
  · -- `d ≤ 0`, i.e. `c ≥ -1/2`
    rcases hd.eq_or_lt with hd | hd
    · rw [hd] at hid; nlinarith
    have hc' : -(1 / 2) < cos θ := by unfold dd at hd; linarith
    have hK : kappa3Sq θ < 0 := by
      have := kappa3Sq_mul θ hs.ne'
      have h3 : 0 < sin θ ^ 2 := by positivity
      nlinarith
    have hθ3 := lt_two_pi_div_three hθ2.le hc'
    have hS0 := S₁_nonneg hs.ne' hh.1 (by linarith [hh.2])
    have hS1 := S₁_le_of_neg hK hh.1
    have hpi := pi_lt_d2
    have hSb : S₁ θ h < 1.05 := by linarith [hh.2]
    have hSsq : S₁ θ h ^ 2 < 1.1025 := by nlinarith
    unfold dd at hd hid
    nlinarith
  · have : 0 ≤ dd θ * (0 + S₁ θ h) ^ 2 := by positivity
    have : 0 < sin θ ^ 2 := by positivity
    nlinarith

lemma Dm_pos {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hh : h ∈ Icc 0 (θ / 2)) :
    0 < Dm θ h := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2
  by_contra hle
  push Not at hle
  have h0 : Dm θ 0 = sin θ := by simp [Dm, C₀_zero, S₁_zero]
  have := intermediate_value_Icc' hh.1 (continuous_Dm θ).continuousOn
    (show (0 : ℝ) ∈ Icc (Dm θ h) (Dm θ 0) from ⟨hle, by rw [h0]; exact hs.le⟩)
  obtain ⟨x, hx, hx0⟩ := this
  exact Dm_ne_zero hθ1 hθ2 ⟨hx.1, hx.2.trans hh.2⟩ hx0


/-! ## The key inequality at a zero

This is the algebraic core of the uniqueness argument: at any zero of the residual the
derivative in `t` is negative.  It plays the role of `∂_u H₃ > 0` in equation (15.12) and the
display after it in the proof of Theorem 13.6.1(a). -/

lemma key_alg {s c σ q C S K : ℝ} (hs : 0 < s) (hc : c < 0) (hsc : s ^ 2 + c ^ 2 = 1)
    (hσ : 0 < σ) (hσq : σ ^ 2 + q ^ 2 = 1) (hK : K * s ^ 2 = c ^ 2 - 1 / 4)
    (hCS : C ^ 2 - K * S ^ 2 = 1) (hS : 0 < S) (hD : 0 < s * C + (-c - 1 / 2) * S)
    (hz : ((1 / 2 - c) * q - 1 / 2 - s * σ) * (s * C + (-c - 1 / 2) * S) - s * σ * S = 0) :
    (-(1 / 2 - c) * σ - s * q) * (s * C + (-c - 1 / 2) * S) -
        ((1 / 2 - c) * q - 1 / 2 - s * σ) * (s * K * S + (-c - 1 / 2) * C) -
      s * q * S + s * σ * C < 0 := by
  set b := 1 / 2 - c with hb
  set d := -c - 1 / 2 with hd
  set D := s * C + d * S with hDdef
  set w := b * q - 1 / 2 with hw
  set P' := (-b * σ - s * q) * D - (w - s * σ) * (s * K * S + d * C) - s * q * S + s * σ * C
    with hP'
  have step1 : σ * D * P' = D ^ 2 * (q / 2 - b) + s ^ 2 * σ ^ 2 := by
    rw [hP', hDdef]
    linear_combination (q * D - σ * (s * K * S + d * C)) * hz + s ^ 2 * σ ^ 2 * hCS -
      b * D ^ 2 * hσq
  have I0 : b * D ^ 2 - d * (D + S) ^ 2 = s ^ 2 := by
    rw [hDdef, hb, hd]
    linear_combination s ^ 2 * hCS + S ^ 2 * hK
  have hZ : w * D - s * σ * (D + S) = 0 := by
    rw [← hz]; ring
  have step2 : s ^ 2 * σ ^ 2 * s ^ 2 = b * s ^ 2 * σ ^ 2 * D ^ 2 - d * w ^ 2 * D ^ 2 := by
    linear_combination (-(s ^ 2 * σ ^ 2)) * I0 + d * (w * D + s * σ * (D + S)) * hZ
  have step3 : s ^ 2 * (σ * D * P') = -(D ^ 2 * w * (s ^ 2 * q + d * w)) := by
    linear_combination s ^ 2 * step1 + step2 + b * s ^ 2 * D ^ 2 * hσq
  have hwpos : 0 < w := by
    have h1 : 0 < s * σ * (D + S) := by positivity
    have h2 : 0 < w * D := by linarith
    exact pos_of_mul_pos_left h2 hD.le
  have hbpos : 0 < b := by rw [hb]; linarith
  have hq : 0 < s ^ 2 * q + d * w := by
    have h1 : b * (s ^ 2 * q + d * w) = 3 / 4 * w + (1 - c ^ 2) / 2 := by
      rw [hw, hb, hd]; linear_combination ((1 / 2 - c) * q) * hsc
    have hs2 : 0 < s ^ 2 := by positivity
    have hc2 : c ^ 2 < 1 := by linarith
    have h2 : 0 < b * (s ^ 2 * q + d * w) := by rw [h1]; linarith
    exact pos_of_mul_pos_right h2 hbpos.le
  have h4 : s ^ 2 * (σ * D * P') < 0 := by
    rw [step3]; have : 0 < D ^ 2 * w * (s ^ 2 * q + d * w) := by positivity
    linarith
  have h5 : 0 < s ^ 2 * (σ * D) := by positivity
  have h6 : s ^ 2 * (σ * D * P') = (s ^ 2 * (σ * D)) * P' := by ring
  rw [h6] at h4
  by_contra hP
  have : 0 ≤ (s ^ 2 * (σ * D)) * P' := mul_nonneg h5.le (not_lt.1 hP)
  linarith


/-! ## A function with negative slope at each of its zeros has at most one zero -/

lemma eventually_neg_right {f : ℝ → ℝ} {f' x : ℝ} (hd : HasDerivAt f f' x) (hf : f x = 0)
    (h : f' < 0) : ∀ᶠ y in 𝓝[>] x, f y < 0 := by
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    ht.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  filter_upwards [ht'.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field, hf, sub_zero] at hy
  have hyx' : 0 < y - x := sub_pos.2 hyx
  have : f y = f y / (y - x) * (y - x) := by field_simp
  rw [this]
  exact mul_neg_of_neg_of_pos hy hyx'

lemma eventually_pos_left {f : ℝ → ℝ} {f' x : ℝ} (hd : HasDerivAt f f' x) (hf : f x = 0)
    (h : f' < 0) : ∀ᶠ y in 𝓝[<] x, 0 < f y := by
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  have ht' : Tendsto (slope f x) (𝓝[<] x) (𝓝 f') :=
    ht.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  filter_upwards [ht'.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field, hf, sub_zero] at hy
  have hyx' : y - x < 0 := sub_neg.2 hyx
  have : f y = f y / (y - x) * (y - x) := by field_simp [hyx'.ne]
  rw [this]
  exact mul_pos_of_neg_of_neg hy hyx'

/-- If a function, continuous on `(a, b)`, has a negative derivative at each of its zeros in
`(a, b)`, then it has at most one zero there. -/
lemma eq_of_zeros {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ioo a b))
    (hd : ∀ x ∈ Ioo a b, f x = 0 → HasDerivAt f (f' x) x ∧ f' x < 0) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = 0 → f y = 0 → x = y := by
  intro x hx y hy hfx hfy
  wlog hxy : x < y generalizing x y
  · rcases lt_or_eq_of_le (not_lt.1 hxy) with h | h
    · exact (this y hy x hx hfy hfx h).symm
    · exact h.symm
  obtain ⟨hdx, hdx'⟩ := hd x hx hfx
  obtain ⟨a₀, hfa₀, ha₀⟩ :=
    ((eventually_neg_right hdx hfx hdx').and (Ioo_mem_nhdsGT hxy)).exists
  have hsub : Icc a₀ y ⊆ Ioo a b := fun p hp => ⟨hx.1.trans (ha₀.1.trans_le hp.1), hp.2.trans_lt hy.2⟩
  have hc' : ContinuousOn f (Icc a₀ y) := hc.mono hsub
  set A := Icc a₀ y ∩ f ⁻¹' {0} with hAdef
  have hA : IsClosed A := hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : A.Nonempty := ⟨y, ⟨ha₀.2.le, le_rfl⟩, hfy⟩
  have hbdd : BddBelow A := ⟨a₀, fun p hp => hp.1.1⟩
  have hzA : sInf A ∈ A := hA.csInf_mem hne hbdd
  set z := sInf A with hz
  have hfz : f z = 0 := hzA.2
  have haz : a₀ < z := lt_of_le_of_ne hzA.1.1 (fun h => by rw [← h] at hfz; linarith)
  have hneg : ∀ p ∈ Ioo a₀ z, f p < 0 := by
    intro p hp
    by_contra hpos
    push Not at hpos
    obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc hp.1.le (hc'.mono
      (Icc_subset_Icc le_rfl (hp.2.le.trans hzA.1.2))) ⟨hfa₀.le, hpos⟩
    have hqA : q ∈ A := ⟨⟨hq.1, hq.2.trans (hp.2.le.trans hzA.1.2)⟩, hfq⟩
    have := csInf_le hbdd hqA
    linarith [hq.2, hp.2]
  obtain ⟨hdz, hdz'⟩ := hd z (hsub hzA.1) hfz
  obtain ⟨p, hp1, hp2⟩ :=
    ((eventually_pos_left hdz hfz hdz').and (Ioo_mem_nhdsLT haz)).exists
  exact absurd (hneg p hp2) (not_lt.2 hp1.le)


/-! ## The residual -/

/-- The left side of the matching equation (13.11), written exactly as in `ThreePhaseSpec`. -/
def Mres (θ t : ℝ) : ℝ :=
  (gI θ (lam3 θ t) t - tan (θ / 2)) * sin θ * C₀ θ (θ / 2 - t) -
    S₁ θ (θ / 2 - t) *
      ((cos θ + 1 / 2) * (tan (θ / 2) + gI θ (lam3 θ t) t) + tan (θ / 2) - sin θ)

/-- The residual multiplied by `sin t`: with `w = b cos t - 1/2`,
`P(t) = (w - s sin t) D(h) - s sin t S₁(h)`, `h = θ/2 - t`.  It is smooth on all of `ℝ`. -/
def Pm (θ t : ℝ) : ℝ :=
  (bb θ * cos t - 1 / 2 - sin θ * sin t) * Dm θ (θ / 2 - t) - sin θ * sin t * S₁ θ (θ / 2 - t)

/-- The derivative of `Pm θ`. -/
def Pd (θ t : ℝ) : ℝ :=
  (-bb θ * sin t - sin θ * cos t) * Dm θ (θ / 2 - t) -
      (bb θ * cos t - 1 / 2 - sin θ * sin t) *
        (sin θ * kappa3Sq θ * S₁ θ (θ / 2 - t) + dd θ * C₀ θ (θ / 2 - t)) -
    sin θ * cos t * S₁ θ (θ / 2 - t) + sin θ * sin t * C₀ θ (θ / 2 - t)

lemma hasDerivAt_Pm (θ t : ℝ) : HasDerivAt (Pm θ) (Pd θ t) t := by
  have hh : HasDerivAt (fun x : ℝ => θ / 2 - x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (θ / 2)
  have hD := (hasDerivAt_Dm θ (θ / 2 - t)).comp t hh
  have hS := (hasDerivAt_S₁ θ (θ / 2 - t)).comp t hh
  have hE : HasDerivAt (fun x => bb θ * cos x - 1 / 2 - sin θ * sin x)
      (bb θ * -sin t - sin θ * cos t) t :=
    (((hasDerivAt_cos t).const_mul (bb θ)).sub_const (1 / 2)).sub
      ((hasDerivAt_sin t).const_mul (sin θ))
  have hF : HasDerivAt (fun x => sin θ * sin x) (sin θ * cos t) t :=
    (hasDerivAt_sin t).const_mul (sin θ)
  have := (hE.mul hD).sub (hF.mul hS)
  refine this.congr_deriv ?_
  unfold Pd; simp only [Function.comp]; ring

lemma continuous_Pm (θ : ℝ) : Continuous (Pm θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Pm θ t).continuousAt

lemma tan_half_mul {θ : ℝ} (hc : cos (θ / 2) ≠ 0) : tan (θ / 2) * (1 + cos θ) = sin θ := by
  have h1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [tan_eq_sin_div_cos, h1, h2]
  field_simp
  ring

lemma gI_lam3 {θ t : ℝ} (ht : sin t ≠ 0) (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0)
    (hτ : tan (θ / 2) * (1 + cos θ) = sin θ) :
    sin t * (gI θ (lam3 θ t) t - tan (θ / 2)) = bb θ * cos t - 1 / 2 - sin θ * sin t := by
  have hτ' : tan (θ / 2) = sin θ / (1 + cos θ) := by field_simp; linarith
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq t
  unfold gI lam3 bb
  rw [sin_sub, hτ']
  field_simp
  linear_combination (-(sin θ) * (1 + cos θ)) * h2 + 2 * cos θ * sin t * h1


lemma sin_mul_Mres {θ t : ℝ} (ht : sin t ≠ 0) (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0)
    (hτ : tan (θ / 2) * (1 + cos θ) = sin θ) : sin t * Mres θ t = Pm θ t := by
  have hE := gI_lam3 ht hs hc hτ
  unfold Mres Pm Dm bb dd
  unfold bb at hE
  linear_combination (sin θ * C₀ θ (θ / 2 - t) - S₁ θ (θ / 2 - t) * (cos θ + 1 / 2)) * hE -
    2 * S₁ θ (θ / 2 - t) * sin t * hτ

/-! ## The main theorem -/

section Main

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma sin_pos' : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2

lemma cos_neg' : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)

lemma one_add_cos_pos : 0 < 1 + cos θ := by
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθ2
  rw [cos_pi] at this; linarith

lemma cos_half_pos : 0 < cos (θ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

lemma tan_half_mul' : tan (θ / 2) * (1 + cos θ) = sin θ :=
  tan_half_mul (cos_half_pos hθ1 hθ2).ne'

lemma Pm_zero_pos : 0 < Pm θ 0 := by
  have hD := Dm_pos hθ1 hθ2 (h := θ / 2 - 0) ⟨by linarith, by linarith⟩
  have hc := cos_neg' hθ1 hθ2
  unfold Pm bb
  simp only [cos_zero, sin_zero, mul_zero, sub_zero, zero_mul] at hD ⊢
  nlinarith

lemma Pm_half_neg : Pm θ (θ / 2) < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hx := cos_half_pos hθ1 hθ2
  have h1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  have h3 := sin_sq_add_cos_sq (θ / 2)
  have hw : bb θ * cos (θ / 2) - 1 / 2 - sin θ * sin (θ / 2) = -(1 + cos (θ / 2)) / 2 := by
    unfold bb; rw [h1, h2]; linear_combination (-2 * cos (θ / 2)) * h3
  unfold Pm
  rw [hw, sub_self, S₁_zero, mul_zero, sub_zero]
  have : Dm θ 0 = sin θ := by simp [Dm, C₀_zero, S₁_zero]
  rw [this]
  have : 0 < (1 + cos (θ / 2)) / 2 * sin θ := by positivity
  linarith


lemma Pd_neg_of_zero {t : ℝ} (ht : t ∈ Ioo 0 (θ / 2)) (hz : Pm θ t = 0) : Pd θ t < 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  have hS : 0 < S₁ θ (θ / 2 - t) := S₁_pos hs.ne' (by linarith [ht.2]) (by linarith [ht.1])
  have hD := Dm_pos hθ1 hθ2 (h := θ / 2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key := key_alg (s := sin θ) (c := cos θ) (σ := sin t) (q := cos t)
    (C := C₀ θ (θ / 2 - t)) (S := S₁ θ (θ / 2 - t)) (K := kappa3Sq θ) hs hc
    (by linarith [sin_sq_add_cos_sq θ]) hσ (by linarith [sin_sq_add_cos_sq t])
    (kappa3Sq_mul θ hs.ne') (C₀_sq_sub θ _) hS (by unfold Dm dd at hD; exact hD)
    (by unfold Pm Dm bb dd at hz; exact hz)
  unfold Pd Dm bb dd
  linarith

lemma spec_iff {t : ℝ} : ThreePhaseSpec θ t ↔ t ∈ Ioo 0 (θ / 2) ∧ Pm θ t = 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hc := one_add_cos_pos hθ1 hθ2
  have hτ := tan_half_mul' hθ1 hθ2
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    rw [← sin_mul_Mres hσ.ne' hs.ne' hc.ne' hτ]
    change sin t * Mres θ t = 0
    have : Mres θ t = 0 := h2
    rw [this, mul_zero]
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have hσ : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    rw [← sin_mul_Mres hσ.ne' hs.ne' hc.ne' hτ] at h2
    exact ⟨h0, h1, (mul_eq_zero.1 h2).resolve_left hσ.ne'⟩

/-- Theorem 13.6.1(a), for every obtuse angle: the matching equation (13.11) has exactly one
solution `t₁ ∈ (0, θ/2)`. -/
theorem existsUnique_of_obtuse : ∃! t₁, ThreePhaseSpec θ t₁ := by
  -- existence, by the intermediate value theorem
  obtain ⟨t₀, ht₀, hPt₀⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ θ / 2 by linarith [pi_pos])
    (continuous_Pm θ).continuousOn
    (show (0 : ℝ) ∈ Icc (Pm θ (θ / 2)) (Pm θ 0) from
      ⟨(Pm_half_neg hθ1 hθ2).le, (Pm_zero_pos hθ1 hθ2).le⟩)
  have ht₀' : t₀ ∈ Ioo 0 (θ / 2) := by
    refine ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩
    · rintro rfl; linarith [Pm_zero_pos hθ1 hθ2]
    · rintro rfl; linarith [Pm_half_neg hθ1 hθ2]
  refine ⟨t₀, (spec_iff hθ1 hθ2).2 ⟨ht₀', hPt₀⟩, fun t ht => ?_⟩
  -- uniqueness: the residual has negative slope at each of its zeros
  obtain ⟨ht, hPt⟩ := (spec_iff hθ1 hθ2).1 ht
  exact eq_of_zeros (continuous_Pm θ).continuousOn
    (fun x hx hzx => ⟨hasDerivAt_Pm θ x, Pd_neg_of_zero hθ1 hθ2 hx hzx⟩) t ht t₀ ht₀' hPt hPt₀

end Main

end ThreePhaseMatch

open ThreePhaseMatch in
/-- **Theorem 13.6.1(a)** (the three-phase family): for every `θ ∈ I₃` the matching equation
(13.11) has exactly one solution `t₁ ∈ (0, θ/2)`. -/
theorem threePhase_existsUnique : ∀ θ ∈ threePhaseRange, ∃! t₁, ThreePhaseSpec θ t₁ := by
  intro θ hθ
  have h1 : π / 2 < arccos (-(1 / 3)) := by
    by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h)
    linarith
  have h2 : arccos (-(4 / 5)) < π := arccos_lt_pi.2 (by norm_num)
  exact existsUnique_of_obtuse (h1.trans_le hθ.1) (hθ.2.trans_lt h2)

end AngledSofa
