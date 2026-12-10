import Mathlib

/-!
# Lemma 7.4.2 (mean speed of a projected arc): the analysis

This file proves the analytic content of **Lemma 7.4.2** of the paper. It depends only on
Mathlib; `SofaProof/Acute/ODE.lean` restates the result in the form frozen in
`SofaProof/Acute/Interfaces.lean`.

For `z ≥ 0` put `D_z(v) = (1 + z + (1 - z) v²)/2`, `I(z) = ∫_0^1 dv / D_z(v)` and
`M(z) = I(z)⁻¹`. Write `J(z) = ∫_0^1 (1 - v²)/2 / D_z(v)² dv`.

* Differentiation under the integral sign gives `I' = -J`, so `M' = M² J`.
* The variational formula for the harmonic mean is used in the following form. Fix `z₀` and
  the trial function `f = M(z₀)/D_{z₀}`, with `∫ f = 1`. The pointwise inequality
  `D_z f² ≥ 2 M(z) f - M(z)²/D_z` integrates to `M(z) ≤ ∫ D_z f² = M(z₀) + M(z₀)² J(z₀)(z - z₀)`.
  So `M` lies below each of its tangent lines. This gives concavity, monotonicity, and the
  bounds of (7.2).
* The closed form `M(cos y) = sin y / y` follows from the antiderivative
  `(2 / sin y) arctan (tan (y/2) v)`; this is the substitution `v = tan(t/2)/tan(y/2)` of the
  printed proof.
-/

noncomputable section

namespace AngledSofa.Acute.ODE

open Real Set MeasureTheory Filter Topology intervalIntegral
open scoped Interval

/-- `D_z(v) = (1 + z + (1 - z) v²)/2`. -/
def Dz (z v : ℝ) : ℝ := (1 + z + (1 - z) * v ^ 2) / 2

/-- `I(z) = ∫_0^1 dv / D_z(v)`. -/
def Iz (z : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, 1 / Dz z v

/-- `M(z) = I(z)⁻¹`. -/
def Mz (z : ℝ) : ℝ := (Iz z)⁻¹

/-- `J(z) = ∫_0^1 (1 - v²)/2 / D_z(v)² dv = -I'(z)`. -/
def Jz (z : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, (1 - v ^ 2) / 2 / Dz z v ^ 2

theorem Dz_ge {z v : ℝ} (hz : -1 / 2 ≤ z) (hv : v ∈ Icc (0 : ℝ) 1) : 1 / 4 ≤ Dz z v := by
  unfold Dz
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  nlinarith [mul_nonneg (show 0 ≤ z + 1 / 2 by linarith) h1, sq_nonneg v]

theorem Dz_pos {z v : ℝ} (hz : -1 / 2 ≤ z) (hv : v ∈ Icc (0 : ℝ) 1) : 0 < Dz z v :=
  lt_of_lt_of_le (by norm_num) (Dz_ge hz hv)

theorem Dz_continuous (z : ℝ) : Continuous (Dz z) := by unfold Dz; fun_prop

theorem inv_Dz_continuousOn {z : ℝ} (hz : -1 / 2 ≤ z) :
    ContinuousOn (fun v => 1 / Dz z v) (Icc 0 1) :=
  continuousOn_const.div (Dz_continuous z).continuousOn fun _ hv => (Dz_pos hz hv).ne'

theorem inv_Dz_intervalIntegrable {z : ℝ} (hz : -1 / 2 ≤ z) :
    IntervalIntegrable (fun v => 1 / Dz z v) volume 0 1 :=
  (inv_Dz_continuousOn hz).intervalIntegrable_of_Icc zero_le_one

theorem kJ_continuousOn {z : ℝ} (hz : -1 / 2 ≤ z) :
    ContinuousOn (fun v => (1 - v ^ 2) / 2 / Dz z v ^ 2) (Icc 0 1) :=
  (by fun_prop : Continuous fun v : ℝ => (1 - v ^ 2) / 2).continuousOn.div
    ((Dz_continuous z).pow 2).continuousOn fun _ hv => pow_ne_zero _ (Dz_pos hz hv).ne'

theorem kJ_intervalIntegrable {z : ℝ} (hz : -1 / 2 ≤ z) :
    IntervalIntegrable (fun v => (1 - v ^ 2) / 2 / Dz z v ^ 2) volume 0 1 :=
  (kJ_continuousOn hz).intervalIntegrable_of_Icc zero_le_one

theorem Iz_pos {z : ℝ} (hz : -1 / 2 ≤ z) : 0 < Iz z :=
  intervalIntegral_pos_of_pos_on (inv_Dz_intervalIntegrable hz)
    (fun _ hv => one_div_pos.2 (Dz_pos hz (Ioo_subset_Icc_self hv))) zero_lt_one

theorem Mz_pos {z : ℝ} (hz : -1 / 2 ≤ z) : 0 < Mz z := inv_pos.2 (Iz_pos hz)

theorem Jz_pos {z : ℝ} (hz : -1 / 2 ≤ z) : 0 < Jz z := by
  refine intervalIntegral_pos_of_pos_on (kJ_intervalIntegrable hz) (fun v hv => ?_) zero_lt_one
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have := Dz_pos hz (Ioo_subset_Icc_self hv)
  positivity

theorem Dz_hasDerivAt (z v : ℝ) : HasDerivAt (fun z => Dz z v) ((1 - v ^ 2) / 2) z := by
  have : (fun z => Dz z v) = fun z => (1 + v ^ 2) / 2 + z * ((1 - v ^ 2) / 2) := by
    funext z; unfold Dz; ring
  rw [this]
  simpa using ((hasDerivAt_id z).mul_const ((1 - v ^ 2) / 2)).const_add ((1 + v ^ 2) / 2)

/-- Differentiation under the integral sign: `I' = -J` on `[0, 1]`. -/
theorem Iz_hasDerivAt {z₀ : ℝ} (hz₀ : 0 ≤ z₀) : HasDerivAt Iz (-Jz z₀) z₀ := by
  have hball : ∀ x ∈ Metric.ball z₀ (1 / 2), -1 / 2 ≤ x := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    linarith [neg_abs_le (x - z₀)]
  have hmem : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (x₀ := z₀) (s := Metric.ball z₀ (1 / 2))
    (F := fun z v => 1 / Dz z v) (F' := fun z v => -((1 - v ^ 2) / 2 / Dz z v ^ 2))
    (bound := fun _ => 8) (Metric.ball_mem_nhds _ (by norm_num))
    (Eventually.of_forall fun z => by
      unfold Dz
      exact (by fun_prop : Measurable fun v : ℝ => 1 / ((1 + z + (1 - z) * v ^ 2) / 2))
        |>.aestronglyMeasurable)
    (inv_Dz_intervalIntegrable (by linarith))
    ((by unfold Dz; fun_prop :
      Measurable fun v : ℝ => -((1 - v ^ 2) / 2 / Dz z₀ v ^ 2)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      have hD := Dz_ge (hball x hx) (hmem t ht)
      have hD0 : 0 < Dz x t := lt_of_lt_of_le (by norm_num) hD
      have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [(hmem t ht).1, (hmem t ht).2]
      have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul hD hD (by norm_num) hD0.le])
    intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx => by
      have hD0 := Dz_pos (hball x hx) (hmem t ht)
      have := (Dz_hasDerivAt x t).inv hD0.ne'
      simp only [one_div]
      exact this.congr_deriv (by ring))
  have := key.2
  unfold Iz Jz
  rw [← intervalIntegral.integral_neg]
  exact this

theorem Mz_hasDerivAt {z₀ : ℝ} (hz₀ : 0 ≤ z₀) : HasDerivAt Mz (Mz z₀ ^ 2 * Jz z₀) z₀ := by
  have h := (Iz_hasDerivAt hz₀).inv (Iz_pos (by linarith)).ne'
  refine h.congr_deriv ?_
  unfold Mz
  field_simp

/-- The tangent-line inequality from the variational formula for the harmonic mean:
`M(z) ≤ M(z₀) + M(z₀)² J(z₀) (z - z₀)`. -/
theorem Mz_le_tangent {z z₀ : ℝ} (hz : -1 / 2 ≤ z) (hz₀ : -1 / 2 ≤ z₀) :
    Mz z ≤ Mz z₀ + Mz z₀ ^ 2 * Jz z₀ * (z - z₀) := by
  set m := Mz z
  set m₀ := Mz z₀
  have hI := Iz_pos hz
  have hI₀ := Iz_pos hz₀
  have hm : m * Iz z = 1 := inv_mul_cancel₀ hI.ne'
  have hm₀ : m₀ * Iz z₀ = 1 := inv_mul_cancel₀ hI₀.ne'
  -- the pointwise inequality `2 m f - m² / D_z ≤ D_z f²` with `f = m₀ / D_{z₀}`
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1,
      2 * m * m₀ * (1 / Dz z₀ v) - m ^ 2 * (1 / Dz z v) ≤
        m₀ ^ 2 * (1 / Dz z₀ v) + m₀ ^ 2 * (z - z₀) * ((1 - v ^ 2) / 2 / Dz z₀ v ^ 2) := by
    intro v hv
    have hD := Dz_pos hz hv
    have hD₀ := Dz_pos hz₀ hv
    have hlin : Dz z v = Dz z₀ v + (z - z₀) * ((1 - v ^ 2) / 2) := by unfold Dz; ring
    have hsq : 0 ≤ (Dz z v * (m₀ / Dz z₀ v) - m) ^ 2 / Dz z v := by positivity
    have e1 : m₀ ^ 2 * (1 / Dz z₀ v) + m₀ ^ 2 * (z - z₀) * ((1 - v ^ 2) / 2 / Dz z₀ v ^ 2) =
        Dz z v * (m₀ / Dz z₀ v) ^ 2 := by
      rw [hlin]; field_simp
    have e2 : (Dz z v * (m₀ / Dz z₀ v) - m) ^ 2 / Dz z v =
        Dz z v * (m₀ / Dz z₀ v) ^ 2 - 2 * m * (m₀ / Dz z₀ v) + m ^ 2 / Dz z v := by
      field_simp; ring
    rw [e1]
    have e3 : 2 * m * m₀ * (1 / Dz z₀ v) - m ^ 2 * (1 / Dz z v) =
        2 * m * (m₀ / Dz z₀ v) - m ^ 2 / Dz z v := by ring
    rw [e3]
    linarith
  have hint := integral_mono_on zero_le_one
    (((inv_Dz_intervalIntegrable hz₀).const_mul (2 * m * m₀)).sub
      ((inv_Dz_intervalIntegrable hz).const_mul (m ^ 2)))
    (((inv_Dz_intervalIntegrable hz₀).const_mul (m₀ ^ 2)).add
      ((kJ_intervalIntegrable hz₀).const_mul (m₀ ^ 2 * (z - z₀)))) hpt
  rw [intervalIntegral.integral_sub ((inv_Dz_intervalIntegrable hz₀).const_mul _)
      ((inv_Dz_intervalIntegrable hz).const_mul _),
    intervalIntegral.integral_add ((inv_Dz_intervalIntegrable hz₀).const_mul _)
      ((kJ_intervalIntegrable hz₀).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  change 2 * m * m₀ * Iz z₀ - m ^ 2 * Iz z ≤ m₀ ^ 2 * Iz z₀ + m₀ ^ 2 * (z - z₀) * Jz z₀ at hint
  have e4 : 2 * m * m₀ * Iz z₀ - m ^ 2 * Iz z = m := by
    linear_combination (2 * m) * hm₀ - m * hm
  have e5 : m₀ ^ 2 * Iz z₀ = m₀ := by linear_combination m₀ * hm₀
  rw [e4, e5] at hint
  linarith

/-- `M(cos y) = sin y / y` for `0 < y < π`. -/
theorem Mz_cos {y : ℝ} (hy0 : 0 < y) (hyπ : y < π) : Mz (cos y) = sin y / y := by
  set u := y / 2 with hu
  have hy : y = 2 * u := by rw [hu]; ring
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 0 < sin u := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v => 2 / sin y * arctan (tan u * v)) (1 / Dz (cos y) v) v := by
    intro v _
    have h := (((hasDerivAt_id v).const_mul (tan u)).arctan).const_mul (2 / sin y)
    refine h.congr_deriv ?_
    simp only [id, mul_one]
    unfold Dz
    rw [hy]
    have hsc := sin_sq_add_cos_sq u
    have hden : 0 < cos u ^ 2 + sin u ^ 2 * v ^ 2 := by positivity
    have e1 : 2 / sin (2 * u) * (1 / (1 + (tan u * v) ^ 2) * tan u) =
        1 / (cos u ^ 2 + sin u ^ 2 * v ^ 2) := by
      rw [sin_two_mul, tan_eq_sin_div_cos]
      field_simp
    have e2 : (1 + cos (2 * u) + (1 - cos (2 * u)) * v ^ 2) / 2 =
        cos u ^ 2 + sin u ^ 2 * v ^ 2 := by
      rw [cos_two_mul]
      linear_combination (-v ^ 2) * hsc
    rw [e1, e2]
  have hI : Iz (cos y) = y / sin y := by
    unfold Iz
    rw [integral_eq_sub_of_hasDerivAt hderiv]
    · simp only [mul_one, mul_zero, arctan_zero]
      rw [arctan_tan (by linarith [pi_pos]) (by linarith)]
      field_simp
      linarith
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (Dz_continuous _).continuousOn fun v hv => ?_
      rw [uIcc_of_le zero_le_one] at hv
      unfold Dz
      have h1 : 0 < 1 + cos y := by
        rw [hy, cos_two_mul]; nlinarith
      have h2 : 0 ≤ 1 - cos y := by linarith [cos_le_one y]
      positivity
  rw [Mz, hI, inv_div]

theorem Mz_one : Mz 1 = 1 := by
  simp [Mz, Iz, Dz]

theorem Jz_one : Jz 1 = 1 / 3 := by
  have : ∀ v : ℝ, (1 - v ^ 2) / 2 / Dz 1 v ^ 2 = 1 / 2 - v ^ 2 / 2 := fun v => by
    unfold Dz; ring
  simp only [Jz, this]
  rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow]
  norm_num

theorem Mz_zero : Mz 0 = 2 / π := by
  have := Mz_cos (y := π / 2) (by positivity) (by linarith [pi_pos])
  rw [cos_pi_div_two, sin_pi_div_two] at this
  rw [this]; field_simp

/-- **Lemma 7.4.2**, analytic content (with `M = Mz`). -/
theorem meanSpeed :
    (∀ y ∈ Ioc 0 (π / 2), Mz (cos y) = sin y / y) ∧ Mz 1 = 1 ∧
      StrictMonoOn Mz (Icc 0 1) ∧ ConcaveOn ℝ (Icc 0 1) Mz ∧
      HasDerivAt Mz (1 / 3) 1 ∧
      ∀ z ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Mz z ∧
        1 / (2 + z) ≤ deriv Mz z / Mz z ∧ (2 + z) / Mz z ≤ π := by
  have hge : ∀ z ∈ Icc (0 : ℝ) 1, -1 / 2 ≤ z := fun z hz => by linarith [hz.1]
  have hconc : ConcaveOn ℝ (Icc 0 1) Mz := by
    refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
    set z := α • x + β • y
    have hz : z ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy hα hβ hαβ
    have h1 := Mz_le_tangent (z := x) (hge x hx) (hge z hz)
    have h2 := Mz_le_tangent (z := y) (hge y hy) (hge z hz)
    have h3 := mul_le_mul_of_nonneg_left h1 hα
    have h4 := mul_le_mul_of_nonneg_left h2 hβ
    simp only [smul_eq_mul] at hz ⊢
    have hzdef : z = α * x + β * y := rfl
    have : α * (Mz z + Mz z ^ 2 * Jz z * (x - z)) + β * (Mz z + Mz z ^ 2 * Jz z * (y - z)) =
        Mz z := by
      rw [hzdef]; linear_combination (Mz z + Mz z ^ 2 * Jz z * (-(α * x) - β * y)) * hαβ
    linarith
  refine ⟨fun y hy => Mz_cos hy.1 (by linarith [hy.2, pi_pos]), Mz_one, ?_, hconc, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := Mz_le_tangent (hge x hx) (hge y hy)
    have hk : 0 < Mz y ^ 2 * Jz y := mul_pos (pow_pos (Mz_pos (hge y hy)) 2) (Jz_pos (hge y hy))
    nlinarith
  · have := Mz_hasDerivAt (z₀ := 1) zero_le_one
    rwa [Mz_one, Jz_one, one_pow, one_mul] at this
  · intro z hz
    have hd := Mz_hasDerivAt hz.1
    have hM := Mz_pos (hge z hz)
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · rw [hd.deriv]
      have hup := Mz_le_tangent (z := z) (hge z hz) (z₀ := 1) (by norm_num)
      rw [Mz_one, Jz_one] at hup
      have hlow := Mz_le_tangent (z := 1) (by norm_num) (hge z hz)
      rw [Mz_one] at hlow
      have hk : 1 / 3 ≤ Mz z ^ 2 * Jz z := by
        rcases hz.2.lt_or_eq with h | h
        · nlinarith
        · subst h; rw [Mz_one, Jz_one]; norm_num
      rw [div_le_div_iff₀ (by linarith [hz.1]) hM]
      nlinarith
    · have hchord := hconc.2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
        (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
        (show (0 : ℝ) ≤ 1 - z by linarith [hz.2]) hz.1 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Mz_zero, Mz_one] at hchord
      rw [div_le_iff₀ hM]
      have hπ := pi_gt_three
      have : π * ((1 - z) * (2 / π) + z) = 2 - 2 * z + π * z := by field_simp
      nlinarith [hz.1]

end AngledSofa.Acute.ODE
