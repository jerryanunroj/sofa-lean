import SofaProof.Acute.RotationReduction

/-!
# Real inequalities for the corner lemma (Theorem 11.2.3)

This file collects the one-variable estimates of the proof of **Theorem 11.2.3** (the corner
lemma), with `m = H(θ)`:

* `two_div_sin_le_hammersleyH`, `two_lt_hammersleyH`: `H(θ) ≥ 2 csc θ` and `H(θ) > 2`
  (Lemma 5.6.1; the paper's proof via the rectangle of width `2/s`);
* `corner_time`: Steps 1, 2 and 4 of the proof of Theorem 11.2.3, as a statement about real
  numbers. If `0 ≤ d ≤ cot ε` and `m ≤ A_ε(d) = 2d + tan(ε/2) − d² tan ε`, then with
  `g = √(1 − (1 − d tan ε)²)` there is a time `0 < t ≤ ε` with `d sin(θ − t) > 1` and
  `g sin t > 1 − cos(ε + t)` (the two clearances of Step 3); moreover `2ε < θ`.
-/

noncomputable section

open Real Set

namespace AngledSofa.Acute

/-- The half-angle parametrization: `sin φ (1 + r²) = 2r`, `cos φ (1 + r²) = 1 − r²` with
`r = tan(φ/2)`. -/
theorem half_angle_tan {φ : ℝ} (h1 : -π < φ) (h2 : φ < π) :
    sin φ * (1 + tan (φ / 2) ^ 2) = 2 * tan (φ / 2) ∧
      cos φ * (1 + tan (φ / 2) ^ 2) = 1 - tan (φ / 2) ^ 2 := by
  have hc : 0 < cos (φ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have e2 : cos φ = 2 * cos (φ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  have hsc := sin_sq_add_cos_sq (φ / 2)
  rw [tan_eq_sin_div_cos, e1, e2]
  constructor
  · field_simp
    linear_combination (sin (φ / 2)) * hsc
  · field_simp
    linear_combination (2 * cos (φ / 2) ^ 2) * hsc

/-- `H(θ) ≥ 2 csc θ` (Lemma 5.6.1, "the area needed to complete a turn"). -/
theorem two_div_sin_le_hammersleyH {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    2 / sin θ ≤ hammersleyH θ := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hz : 0 < θ - sin θ * cos θ := by linarith [sin_mul_cos_lt hθ0]
  have hsc := sin_sq_add_cos_sq θ
  set s := sin θ
  set c := cos θ
  set z := θ - s * c
  -- `s ≥ θ c`
  have hsθc : θ * c ≤ s := by
    rcases hθ1.lt_or_eq with h | h
    · have hc' : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      have ht := Real.le_tan hθ0.le h
      rw [tan_eq_sin_div_cos, le_div_iff₀ hc'] at ht
      exact ht
    · have : c = 0 := by simp only [c, h, cos_pi_div_two]
      rw [this, mul_zero]; exact hs.le
  -- the quadratic bound `s²/z ≥ 2/s − z/s⁴`
  have hq : 2 / s - z / s ^ 4 ≤ s ^ 2 / z := by
    rw [div_sub_div _ _ hs.ne' (by positivity), div_le_div_iff₀ (by positivity) hz]
    nlinarith [sq_nonneg (s ^ 3 - z), pow_pos hs 4, pow_pos hs 5]
  -- `θ + c/s − z/s⁴ ≥ 0`
  have hr : 0 ≤ θ + c / s - z / s ^ 4 := by
    have e : θ + c / s - z / s ^ 4 = (1 + s ^ 2) * c * (s - θ * c) / s ^ 4 := by
      field_simp
      simp only [z]
      linear_combination (θ * s ^ 2 + θ) * hsc
    rw [e]
    have : 0 ≤ s - θ * c := by linarith
    positivity
  have hH : hammersleyH θ = θ + c / s + s ^ 2 / z := rfl
  rw [hH]
  linarith

/-- `H(θ) > 2`. -/
theorem two_lt_hammersleyH {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : 2 < hammersleyH θ := by
  have hpi := pi_gt_three
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  rcases hθ1.lt_or_eq with h | h
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have hs1 : sin θ < 1 := by nlinarith [sin_sq_add_cos_sq θ]
    have h2 : 2 < 2 / sin θ := by rw [lt_div_iff₀ hs]; linarith
    linarith [two_div_sin_le_hammersleyH hθ0 hθ1]
  · rw [h, hammersleyH, sin_pi_div_two, cos_pi_div_two]
    have hp : 0 < π := pi_pos
    have e : π / 2 + 0 / 1 + 1 ^ 2 / (π / 2 - 1 * 0) - 2 = (π - 2) ^ 2 / (2 * π) := by
      field_simp; ring
    have : 0 < (π - 2) ^ 2 / (2 * π) := by
      have : 0 < π - 2 := by linarith
      positivity
    linarith



end AngledSofa.Acute

namespace AngledSofa.Acute

theorem tan_half_mul_sin {φ : ℝ} (h1 : -π < φ) (h2 : φ < π) :
    tan (φ / 2) * sin φ = 1 - cos φ := by
  obtain ⟨e1, e2⟩ := half_angle_tan h1 h2
  have h : 0 < 1 + tan (φ / 2) ^ 2 := by positivity
  have : (tan (φ / 2) * sin φ - (1 - cos φ)) * (1 + tan (φ / 2) ^ 2) = 0 := by
    linear_combination tan (φ / 2) * e1 + e2
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

lemma one_le_cos_mul_of_poly {x m c : ℝ} (hx : 0 < x) (hm : 2 ≤ m) (hmx : m * x ≤ 1)
    (hc : 0 < c) (hc2 : c ^ 2 = 1 - x ^ 2) : 1 ≤ c * (1 + m * x) := by
  have hmx0 : 0 ≤ m * x := by positivity
  have h4 : 2 * m * x ^ 2 ≤ 2 * x := by nlinarith
  have h6 : m ^ 2 * x ^ 2 ≤ 1 := by nlinarith
  have h5 : m ^ 2 * x ^ 3 ≤ x := by nlinarith
  have hb : 0 ≤ 2 * m + (m ^ 2 - 1) * x - 2 * m * x ^ 2 - m ^ 2 * x ^ 3 := by nlinarith
  have h3 : 1 ≤ (c * (1 + m * x)) ^ 2 := by
    have e : (c * (1 + m * x)) ^ 2 - 1 =
        x * (2 * m + (m ^ 2 - 1) * x - 2 * m * x ^ 2 - m ^ 2 * x ^ 3) := by
      rw [mul_pow, hc2]; ring
    have : 0 ≤ x * (2 * m + (m ^ 2 - 1) * x - 2 * m * x ^ 2 - m ^ 2 * x ^ 3) :=
      mul_nonneg hx.le hb
    linarith
  have hpos : 0 < c * (1 + m * x) := mul_pos hc (by linarith)
  nlinarith

/-- `m − tan(ε/2) ≥ m² sin ε cos ε` when `m sin ε ≤ 1` and `m ≥ 2` (Step 4 of the proof of
Theorem 11.2.3: the quotient `(m − τ_ε)/(sin ε cos ε)` is at least `m²`). -/
theorem sub_tan_half_ge {ε m : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (hm : 2 ≤ m)
    (hsm : m * sin ε ≤ 1) : m ^ 2 * sin ε * cos ε ≤ m - tan (ε / 2) := by
  have hpi := pi_gt_three
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hsc := sin_sq_add_cos_sq ε
  obtain ⟨h1, h2⟩ := half_angle_tan (φ := ε) (by linarith) (by linarith)
  have hτ : tan (ε / 2) * sin ε = 1 - cos ε := by
    have : 0 < 1 + tan (ε / 2) ^ 2 := by positivity
    nlinarith
  have hkey := one_le_cos_mul_of_poly hs hm hsm hc (by linarith)
  have e : (m - tan (ε / 2)) * sin ε - m ^ 2 * sin ε * cos ε * sin ε =
      (1 - m * sin ε) * (cos ε * (1 + m * sin ε) - 1) := by
    linear_combination -hτ
  have hpos : 0 ≤ (1 - m * sin ε) * (cos ε * (1 + m * sin ε) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have : m ^ 2 * sin ε * cos ε * sin ε ≤ (m - tan (ε / 2)) * sin ε := by linarith
  exact le_of_mul_le_mul_right this hs

lemma two_mul_lt_of_two_sin_le {ε θ : ℝ} (_hε0 : 0 < ε) (hε1 : ε < π / 2) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ π / 2)
    (h : 2 * sin ε ≤ sin θ) : 2 * ε < θ := by
  have hpi := pi_gt_three
  by_contra hcon
  push Not at hcon
  have hh : sin (θ / 2) ≤ sin ε :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs2 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2' : 0 ≤ cos (θ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsc := sin_sq_add_cos_sq (θ / 2)
  have hc2 : cos (θ / 2) < 1 := by nlinarith
  have e : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have : sin θ < 2 * sin (θ / 2) := by
    rw [e]; nlinarith [mul_lt_mul_of_pos_left hc2 hs2]
  linarith

/-- Step 1 of the proof of Theorem 11.2.3: `A_ε(d) ≤ 1/sin ε` for every `d`. -/
lemma areaA_le_inv_sin {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) :
    2 * d + tan (ε / 2) - d ^ 2 * tan ε ≤ 1 / sin ε := by
  have hpi := pi_gt_three
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  obtain ⟨h1, h2⟩ := half_angle_tan (φ := ε) (by linarith) (by linarith)
  have hτ : tan (ε / 2) = (1 - cos ε) / sin ε := by
    rw [eq_div_iff hs.ne']; exact tan_half_mul_sin (by linarith) (by linarith)
  have e : 1 / sin ε - (2 * d + tan (ε / 2) - d ^ 2 * tan ε) =
      (cos ε - d * sin ε) ^ 2 / (sin ε * cos ε) := by
    rw [hτ, tan_eq_sin_div_cos]; field_simp; ring
  have : 0 ≤ (cos ε - d * sin ε) ^ 2 / (sin ε * cos ε) := by positivity
  linarith

/-- Step 4: the chord `g = √(1 − (1 − d tan ε)²)` satisfies `g ≥ m sin ε`. -/
lemma mul_sin_le_chord {ε m d : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (hm : 2 ≤ m)
    (hsm : m * sin ε ≤ 1) (hA : m ≤ 2 * d + tan (ε / 2) - d ^ 2 * tan ε) :
    m * sin ε ≤ √(1 - (1 - d * tan ε) ^ 2) := by
  have hpi := pi_gt_three
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have ht : tan ε = sin ε / cos ε := tan_eq_sin_div_cos ε
  have ht0 : 0 < tan ε := by rw [ht]; positivity
  have htc : tan ε * cos ε = sin ε := by rw [ht]; field_simp
  apply Real.le_sqrt_of_sq_le
  have hkey := sub_tan_half_ge hε0 hε1 hm hsm
  have e : 1 - (1 - d * tan ε) ^ 2 =
      tan ε * (2 * d + tan (ε / 2) - d ^ 2 * tan ε - tan (ε / 2)) := by ring
  rw [e]
  have h1 : tan ε * (m - tan (ε / 2)) ≤
      tan ε * (2 * d + tan (ε / 2) - d ^ 2 * tan ε - tan (ε / 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have h2 : (m * sin ε) ^ 2 ≤ tan ε * (m - tan (ε / 2)) := by
    have : tan ε * (m ^ 2 * sin ε * cos ε) = (m * sin ε) ^ 2 := by
      rw [← htc]; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hkey ht0.le
  linarith

/-- The time of Step 4: `t = 2 arctan(tan(θ/2) tan(ε/2))`, with its half-angle data. -/
lemma corner_time_data {a : ℝ} (_ha : 0 < a) :
    0 < cos (arctan a) ∧ sin (arctan a) = a * cos (arctan a) ∧
      cos (arctan a) ^ 2 * (1 + a ^ 2) = 1 ∧
      sin (2 * arctan a) = 2 * a * cos (arctan a) ^ 2 ∧
      cos (2 * arctan a) = (1 - a ^ 2) * cos (arctan a) ^ 2 := by
  have hcy : 0 < cos (arctan a) := cos_arctan_pos a
  have hsy : sin (arctan a) = a * cos (arctan a) := by
    have := tan_arctan a
    rw [tan_eq_sin_div_cos] at this
    field_simp at this
    linarith
  have hcy2 : cos (arctan a) ^ 2 * (1 + a ^ 2) = 1 := by
    have := sin_sq_add_cos_sq (arctan a)
    rw [hsy] at this
    linarith
  refine ⟨hcy, hsy, hcy2, ?_, ?_⟩
  · rw [sin_two_mul, hsy]; ring
  · rw [cos_two_mul]; linear_combination hcy2

/-- The `β`-clearance identity: if `tan(t/2) = tan(θ/2) tan(ε/2)`, then
`(1 − cos(ε + t))/(sin t sin ε) = 1 + csc θ`. -/
lemma one_sub_cos_add_eq {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π) :
    1 - cos (ε + 2 * arctan (tan (θ / 2) * tan (ε / 2))) =
      (1 + 1 / sin θ) * sin (2 * arctan (tan (θ / 2) * tan (ε / 2))) * sin ε := by
  have hpi := pi_gt_three
  obtain ⟨hε1', hε2'⟩ := half_angle_tan (φ := ε) (by linarith) (by linarith)
  obtain ⟨hθ1', hθ2'⟩ := half_angle_tan (φ := θ) (by linarith) (by linarith)
  have hτ0 : 0 < tan (ε / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hr0 : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  set τ := tan (ε / 2)
  set r := tan (θ / 2)
  obtain ⟨-, -, hcy2, hst, hct⟩ := corner_time_data (mul_pos hr0 hτ0)
  have h1 : 0 < 1 + r ^ 2 := by positivity
  have h2 : 0 < 1 + τ ^ 2 := by positivity
  have h3 : 0 < 1 + (r * τ) ^ 2 := by positivity
  have hs' : sin θ = 2 * r / (1 + r ^ 2) := by field_simp; linarith
  have hsε' : sin ε = 2 * τ / (1 + τ ^ 2) := by field_simp; linarith
  have hcε' : cos ε = (1 - τ ^ 2) / (1 + τ ^ 2) := by field_simp; linarith
  have hcy' : cos (arctan (r * τ)) ^ 2 = 1 / (1 + (r * τ) ^ 2) := by field_simp; linarith
  rw [cos_add, hst, hct, hs', hsε', hcε', hcy']
  field_simp
  ring

/-- The `α`-clearance identity: `sin θ − sin(θ − 2y) = tan y (cos(θ − 2y) + cos θ)`. -/
lemma sin_sub_sin_sub_eq {θ a : ℝ} (ha : 0 < a) :
    sin θ - sin (θ - 2 * arctan a) = a * (cos (θ - 2 * arctan a) + cos θ) := by
  obtain ⟨-, -, hcy2, hst, hct⟩ := corner_time_data ha
  rw [sin_sub, cos_sub, hst, hct]
  linear_combination (-(sin θ) + a * cos θ) * hcy2


/-- `sin(θ − t) > tan ε` for `0 ≤ t ≤ ε` when `2ε < θ ≤ π/2` (Step 4: `D < cot ε`). -/
lemma tan_lt_sin_sub {θ ε t : ℝ} (hε0 : 0 < ε) (h2ε : 2 * ε < θ) (hθ1 : θ ≤ π / 2)
    (hsε2 : 2 * sin ε ≤ sin θ) (ht0 : 0 ≤ t) (ht : t ≤ ε) : tan ε < sin (θ - t) := by
  have hpi := pi_gt_three
  have hε1 : ε < π / 2 := by linarith
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have h1 : sin (θ - ε) ≤ sin (θ - t) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h2 : sin (θ - ε) = sin θ * cos ε - cos θ * sin ε := sin_sub θ ε
  have h3 : cos θ < cos (2 * ε) := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2ε
  rw [cos_two_mul] at h3
  have hc1 : cos ε ≤ 1 := cos_le_one ε
  have h6 : cos θ * cos ε ≤ cos θ := mul_le_of_le_one_right hc hc1
  have h4 : sin ε / cos ε < sin ε * (2 * cos ε - cos θ) := by
    rw [div_lt_iff₀ hcε]
    have : 1 < 2 * cos ε * cos ε - cos θ * cos ε := by nlinarith
    have : sin ε * 1 < sin ε * (2 * cos ε * cos ε - cos θ * cos ε) :=
      mul_lt_mul_of_pos_left this hsε
    nlinarith
  have h5 : sin ε * (2 * cos ε - cos θ) ≤ sin θ * cos ε - cos θ * sin ε := by
    have := mul_le_mul_of_nonneg_right hsε2 hcε.le
    nlinarith
  rw [tan_eq_sin_div_cos]
  linarith

/-- Step 4, the `α`-clearance: at the time `t = 2 arctan(tan(θ/2) tan(ε/2))`,
`d sin(θ − t) > 1`. -/
lemma alpha_clearance {θ ε m d : ℝ} (hε0 : 0 < ε) (h2ε : 2 * ε < θ) (hθ1 : θ ≤ π / 2)
    (hsε2 : 2 * sin ε ≤ sin θ) (hm2 : 2 / sin θ ≤ m) (hd1 : d * tan ε ≤ 1)
    (hA : m ≤ 2 * d + tan (ε / 2) - d ^ 2 * tan ε)
    (ht : 2 * arctan (tan (θ / 2) * tan (ε / 2)) ≤ ε) :
    1 < d * sin (θ - 2 * arctan (tan (θ / 2) * tan (ε / 2))) := by
  have hpi := pi_gt_three
  have hθ0 : 0 < θ := by linarith
  have hε1 : ε < π / 2 := by linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  obtain ⟨-, hθ2'⟩ := half_angle_tan (φ := θ) (by linarith) (by linarith)
  have hτ0 : 0 < tan (ε / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hr0 : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have h2τ : 2 * tan (ε / 2) < tan ε := by
    have e := tan_half_mul_one_add_cos (θ := ε) hsε.ne'
    rw [tan_eq_sin_div_cos ε, lt_div_iff₀ hcε]
    have hc1 : cos ε < 1 := by nlinarith [sin_sq_add_cos_sq ε]
    have : 0 < tan (ε / 2) * (1 - cos ε) := mul_pos hτ0 (by linarith)
    linarith
  have htε0 : 0 < tan ε := by rw [tan_eq_sin_div_cos]; positivity
  set τ := tan (ε / 2)
  set r := tan (θ / 2)
  set tε := tan ε
  set a := r * τ with ha
  have ha0 : 0 < a := mul_pos hr0 hτ0
  set t := 2 * arctan a with htdef
  have ht0 : 0 < t := by
    have : 0 < arctan a := by rw [← arctan_zero]; exact arctan_strictMono ha0
    linarith
  set v := θ - t with hv
  have hsvt : tε < sin v := tan_lt_sin_sub hε0 h2ε hθ1 hsε2 ht0.le ht
  have hsv0 : 0 < sin v := lt_trans htε0 hsvt
  have hcv0 : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hid : sin θ - sin v = a * (cos v + cos θ) := sin_sub_sin_sub_eq ha0
  have hsvs : sin v ≤ sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hrc : 2 * r * cos θ ≤ 1 - r ^ 2 := by
    have : 2 * r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    have := mul_le_mul_of_nonneg_right this hc
    linarith
  have hrv : 2 * r * cos v ≤ r ^ 2 + cos v ^ 2 := by nlinarith [sq_nonneg (r - cos v)]
  have hsv2 := sin_sq_add_cos_sq v
  -- `A(D) < 2/s` with `D = 1/sin v`
  have hAD : 2 / sin v + τ - (1 / sin v) ^ 2 * tε < 2 / sin θ := by
    have h1 : 2 * sin v * (sin θ - sin v) / sin θ ≤ 2 * a * (cos v + cos θ) := by
      rw [hid, div_le_iff₀ hs]
      have : 0 ≤ a * (cos v + cos θ) := by positivity
      have := mul_le_mul_of_nonneg_left hsvs this
      linarith
    have h2 : 2 * a * (cos v + cos θ) < r * tε * (cos v + cos θ) := by
      rw [ha]
      have : 0 < r * (cos v + cos θ) := by positivity
      have := mul_lt_mul_of_pos_left h2τ this
      linarith
    have h4 : r * (cos v + cos θ) ≤ (2 - sin v ^ 2) / 2 := by linarith
    have h3 : r * tε * (cos v + cos θ) ≤ tε * (2 - sin v ^ 2) / 2 := by
      have := mul_le_mul_of_nonneg_left h4 htε0.le
      linarith
    have hlt : 2 * sin v * (sin θ - sin v) / sin θ < tε * (2 - sin v ^ 2) / 2 := by linarith
    have e1 : 2 / sin v - 2 / sin θ = 2 * sin v * (sin θ - sin v) / sin θ / sin v ^ 2 := by
      field_simp
    have e2 : tε * ((1 / sin v) ^ 2 - 1 / 2) = tε * (2 - sin v ^ 2) / 2 / sin v ^ 2 := by
      field_simp
    have h5 : 2 / sin v - 2 / sin θ < tε * ((1 / sin v) ^ 2 - 1 / 2) := by
      rw [e1, e2]
      exact div_lt_div_of_pos_right hlt (by positivity)
    linarith
  have hDt : 1 / sin v * tε < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hsv0]; exact hsvt
  by_contra hcon
  push Not at hcon
  have hdD : d ≤ 1 / sin v := by rw [le_div_iff₀ hsv0]; linarith
  have hmono : 2 * d + τ - d ^ 2 * tε ≤ 2 / sin v + τ - (1 / sin v) ^ 2 * tε := by
    have e : 2 / sin v + τ - (1 / sin v) ^ 2 * tε - (2 * d + τ - d ^ 2 * tε) =
        (1 / sin v - d) * (2 - tε * (1 / sin v + d)) := by
      field_simp; ring
    have : 0 ≤ (1 / sin v - d) * (2 - tε * (1 / sin v + d)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- **Theorem 11.2.3**, Steps 1, 2 and 4 (the real-number part). Let `0 < ε < θ ≤ π/2`,
`m ≥ 2 csc θ`, `m > 2`, `0 ≤ d` with `d tan ε ≤ 1` (i.e. `d ≤ cot ε`), and
`m ≤ A_ε(d) = 2d + tan(ε/2) − d² tan ε`. Put `g = √(1 − (1 − d tan ε)²)`. Then `2ε < θ`, and the
time `t` with `tan(t/2) = tan(θ/2) tan(ε/2)` satisfies `0 < t ≤ ε`, `d sin(θ − t) > 1` and
`g sin t > 1 − cos(ε + t)`. -/
theorem corner_time {θ ε m d : ℝ} (hε0 : 0 < ε) (hεθ : ε < θ) (hθ1 : θ ≤ π / 2)
    (hm2 : 2 / sin θ ≤ m) (hm : 2 < m) (hd1 : d * tan ε ≤ 1)
    (hA : m ≤ 2 * d + tan (ε / 2) - d ^ 2 * tan ε) :
    2 * ε < θ ∧ ∃ t, 0 < t ∧ t ≤ ε ∧ 1 < d * sin (θ - t) ∧
      1 - cos (ε + t) < √(1 - (1 - d * tan ε) ^ 2) * sin t := by
  have hpi := pi_gt_three
  have hθ0 : 0 < θ := by linarith
  have hε1 : ε < π / 2 := by linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hAle := areaA_le_inv_sin (d := d) hε0 hε1
  have hmsε : m * sin ε ≤ 1 := by
    have h1 : m ≤ 1 / sin ε := hA.trans hAle
    rw [le_div_iff₀ hsε] at h1; linarith
  have hsε2 : 2 * sin ε ≤ sin θ := by
    have h1 : 2 / sin θ ≤ 1 / sin ε := hm2.trans (hA.trans hAle)
    rw [div_le_div_iff₀ hs hsε] at h1; linarith
  have h2ε := two_mul_lt_of_two_sin_le hε0 hε1 hθ0 hθ1 hsε2
  refine ⟨h2ε, ?_⟩
  have hg := mul_sin_le_chord hε0 hε1 hm.le hmsε hA
  have hτ0 : 0 < tan (ε / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hr0 : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hr1 : tan (θ / 2) ≤ 1 := by
    rcases (show θ / 2 ≤ π / 4 by linarith).lt_or_eq with h | h
    · have : tan (θ / 2) < tan (π / 4) :=
        tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h
      rw [tan_pi_div_four] at this; exact this.le
    · rw [h, tan_pi_div_four]
  set a := tan (θ / 2) * tan (ε / 2) with ha
  have ha0 : 0 < a := mul_pos hr0 hτ0
  have haτ : a ≤ tan (ε / 2) := by
    have := mul_le_mul_of_nonneg_right hr1 hτ0.le
    linarith
  have hy0 : 0 < arctan a := by rw [← arctan_zero]; exact arctan_strictMono ha0
  have hyε : arctan a ≤ ε / 2 := by
    have : arctan a ≤ arctan (tan (ε / 2)) := arctan_strictMono.monotone haτ
    rwa [arctan_tan (by linarith) (by linarith)] at this
  have ht : 2 * arctan a ≤ ε := by linarith
  have hst0 : 0 < sin (2 * arctan a) := by
    rw [(corner_time_data ha0).2.2.2.1]
    have := (corner_time_data ha0).1
    positivity
  refine ⟨2 * arctan a, by linarith, ht, alpha_clearance hε0 h2ε hθ1 hsε2 hm2 hd1 hA ht, ?_⟩
  rw [one_sub_cos_add_eq hθ0 (by linarith) hε0 (by linarith)]
  have hm1 : 1 + 1 / sin θ < m := by
    have hs1 : sin θ ≤ 1 := sin_le_one θ
    have : 1 ≤ 1 / sin θ := by rw [le_div_iff₀ hs]; linarith
    have h2s : 2 / sin θ = 1 / sin θ + 1 / sin θ := by ring
    linarith
  have h1 : (1 + 1 / sin θ) * sin ε < m * sin ε := mul_lt_mul_of_pos_right hm1 hsε
  have h2 : m * sin ε * sin (2 * arctan a) ≤ √(1 - (1 - d * tan ε) ^ 2) * sin (2 * arctan a) :=
    mul_le_mul_of_nonneg_right hg hst0.le
  have h3 : (1 + 1 / sin θ) * sin ε * sin (2 * arctan a) < m * sin ε * sin (2 * arctan a) :=
    mul_lt_mul_of_pos_right h1 hst0
  calc (1 + 1 / sin θ) * sin (2 * arctan a) * sin ε
      = (1 + 1 / sin θ) * sin ε * sin (2 * arctan a) := by ring
    _ < _ := lt_of_lt_of_le h3 h2

end AngledSofa.Acute
