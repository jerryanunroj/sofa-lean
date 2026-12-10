import SofaStatement.Challenge

/-!
# The critical angle `φStar` (Lemma 8.6.1)

We prove that the equation `ζ(x) = x cot x - log (1 + 2 cos x - cos² x) = 0` has exactly one
solution in `(0, π/2)` (`phiStar_existsUnique`), so that `φStar` satisfies `PhiStarSpec`
unconditionally, and that `ζ > 0` on `(0, φStar)` and `ζ < 0` on `(φStar, π/2)`
(Lemma 8.6.1).  We also show `π/4 < φStar`.

Following the paper, with `c = cos θ`, `s = sin θ`, `w = θ cot θ`, we use
`D(θ) = c + (e^w - 1) / c`, whose comparison with `2` has the sign of `ζ(θ)`.  The derivative of
`D` satisfies `c² s² D'(θ) = s (c⁴ - (1 + (w - 1) e^w))`, and `1 + (w - 1) e^w ≥ w³ > c³ > c⁴`
because `e^w ≤ 1 + w + w²` and `c < w < 1` on `(0, π/2)`.  So `D` is strictly decreasing.
`D(π/4) > 2`, and `D ≤ c + (θ / s) e^w`, whose value at `π/2` is `π/2 < 2`; the intermediate
value theorem then gives the root.
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology

namespace PhiStar

/-- The exponential estimate `e^w ≤ 1 + w + w²` for `0 ≤ w ≤ 1`. -/
theorem exp_le_one_add_add_sq {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    exp w ≤ 1 + w + w ^ 2 := by
  have h := Real.exp_bound (x := w) (by rw [abs_of_nonneg h0]; exact h1) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, abs_of_nonneg h0] at h
  have := (abs_le.mp h).2
  norm_num at this
  nlinarith

/-- `w³ ≤ 1 + (w - 1) e^w` for `0 ≤ w ≤ 1`. -/
theorem cube_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    w ^ 3 ≤ 1 + (w - 1) * exp w := by
  have := exp_le_one_add_add_sq h0 h1
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.mpr h1)]


/-- `w(θ) = θ cot θ`. -/
def w (θ : ℝ) : ℝ := θ * (cos θ / sin θ)

/-- The function `D(θ) = cos θ + (e^{θ cot θ} - 1) / cos θ` of Lemma 8.6.1. -/
def D (θ : ℝ) : ℝ := cos θ + (exp (w θ) - 1) / cos θ

/-- The derivative of `D`. -/
def D' (θ : ℝ) : ℝ :=
  -sin θ + (exp (w θ) * (cos θ / sin θ + θ * ((-sin θ * sin θ - cos θ * cos θ) / sin θ ^ 2)) *
    cos θ - (exp (w θ) - 1) * -sin θ) / cos θ ^ 2

theorem hasDerivAt_D {θ : ℝ} (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : HasDerivAt D (D' θ) θ := by
  have h1 := ((hasDerivAt_id θ).mul ((hasDerivAt_cos θ).div (hasDerivAt_sin θ) hs))
  have h2 := (hasDerivAt_cos θ).add ((((h1.exp).sub_const 1)).div (hasDerivAt_cos θ) hc)
  have h3 : HasDerivAt D _ θ := h2
  convert h3 using 1
  simp [D', w]

theorem D'_neg {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : D' θ < 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hsc := sin_sq_add_cos_sq θ
  have hws : w θ * sin θ = θ * cos θ := by
    simp only [w]; field_simp
  have hcw : cos θ < w θ := by
    have := sin_lt h0
    simp only [w]
    rw [← mul_div_assoc, lt_div_iff₀ hs]
    nlinarith
  have hw1 : w θ < 1 := by
    have := lt_tan h0 h1
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    simp only [w]
    rw [← mul_div_assoc, div_lt_one hs]
    linarith
  have hc1 : cos θ < 1 := by nlinarith
  have key : cos θ ^ 4 < 1 + (w θ - 1) * exp (w θ) := by
    have := cube_le (hc.trans hcw).le hw1.le
    have : cos θ ^ 3 < w θ ^ 3 := by gcongr
    have : cos θ ^ 4 < cos θ ^ 3 := by
      have : 0 < cos θ ^ 3 := by positivity
      nlinarith
    linarith
  unfold D'
  set s := sin θ
  set c := cos θ
  set E := exp (w θ)
  have hwd : c / s + θ * ((-s * s - c * c) / s ^ 2) = (c * s - θ) / s ^ 2 := by
    field_simp
    linear_combination (-θ) * hsc
  have hN : E * ((c * s - θ) / s ^ 2) * c - (E - 1) * -s - s * c ^ 2 =
      (c ^ 4 - (1 + (w θ - 1) * E)) / s := by
    field_simp
    linear_combination E * hws + (E * s - s * (1 + c ^ 2)) * hsc
  rw [hwd]
  have hX : E * ((c * s - θ) / s ^ 2) * c - (E - 1) * -s < s * c ^ 2 := by
    have : (c ^ 4 - (1 + (w θ - 1) * E)) / s < 0 := div_neg_of_neg_of_pos (by linarith) hs
    linarith
  have := (div_lt_iff₀ (by positivity : (0:ℝ) < c ^ 2)).mpr hX
  linarith

theorem continuousAt_D {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : ContinuousAt D θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  exact (hasDerivAt_D hs.ne' hc.ne').continuousAt

/-- `D` is strictly decreasing on `(0, π/2)` (Lemma 8.6.1). -/
theorem D_strictAntiOn : StrictAntiOn D (Ioo 0 (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2))
  · intro θ hθ
    exact (continuousAt_D hθ.1 hθ.2).continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    rw [(hasDerivAt_D hs.ne' hc.ne').deriv]
    exact D'_neg hθ.1 hθ.2

/-- The function `ζ(x) = x cot x - log (1 + 2 cos x - cos² x)` of Lemma 8.6.1. -/
def zeta (x : ℝ) : ℝ := x * (cos x / sin x) - log (1 + 2 * cos x - cos x ^ 2)

theorem zeta_eq (x : ℝ) :
    zeta x = x * (cos x / sin x) - log (1 + 2 * cos x - cos x ^ 2) := rfl

theorem zeta_pos_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : 0 < zeta θ ↔ 2 < D θ := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hc1 : cos θ ≤ 1 := cos_le_one θ
  have hq : 0 < 1 + 2 * cos θ - cos θ ^ 2 := by nlinarith
  rw [zeta, ← w, sub_pos, log_lt_iff_lt_exp hq, D, ← sub_lt_iff_lt_add', lt_div_iff₀ hc]
  constructor <;> intro h <;> nlinarith

theorem zeta_neg_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : zeta θ < 0 ↔ D θ < 2 := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hc1 : cos θ ≤ 1 := cos_le_one θ
  have hq : 0 < 1 + 2 * cos θ - cos θ ^ 2 := by nlinarith
  rw [zeta, ← w, sub_neg, lt_log_iff_exp_lt hq, D, ← lt_sub_iff_add_lt', div_lt_iff₀ hc]
  constructor <;> intro h <;> nlinarith

theorem zeta_eq_zero_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : zeta θ = 0 ↔ D θ = 2 := by
  constructor
  · intro h
    rcases lt_trichotomy (D θ) 2 with h' | h' | h'
    · have := (zeta_neg_iff h0 h1).mpr h'; linarith
    · exact h'
    · have := (zeta_pos_iff h0 h1).mpr h'; linarith
  · intro h
    rcases lt_trichotomy (zeta θ) 0 with h' | h' | h'
    · have := (zeta_neg_iff h0 h1).mp h'; linarith
    · exact h'
    · have := (zeta_pos_iff h0 h1).mp h'; linarith

theorem phiStarSpec_iff_D (x : ℝ) : PhiStarSpec x ↔ 0 < x ∧ x < π / 2 ∧ D x = 2 := by
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, (zeta_eq_zero_iff h0 h1).mp h⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, (zeta_eq_zero_iff h0 h1).mpr h⟩

/-- `D(π/4) > 2`, i.e. `e^{π/4} > 1/2 + √2`. -/
theorem two_lt_D_pi_div_four : 2 < D (π / 4) := by
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have h43 : 4 / 3 < √2 := by nlinarith
  have hE : 2.03 < exp (π / 4) := by
    have := quadratic_le_exp_of_nonneg (x := π / 4) (by linarith [pi_pos])
    nlinarith [pi_gt_three]
  have hw : w (π / 4) = π / 4 := by
    simp only [w, cos_pi_div_four, sin_pi_div_four]
    rw [div_self (by positivity), mul_one]
  simp only [D, hw, cos_pi_div_four]
  have h : (exp (π / 4) - 1) / (√2 / 2) = (exp (π / 4) - 1) * √2 := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-(exp (π / 4) - 1) / 2) * hsq
  rw [h]
  nlinarith [mul_pos (sub_pos.mpr h43) (show (0:ℝ) < exp (π / 4) - 1 / 2 by linarith)]

/-- An upper bound for `D` that is continuous at `π/2`. -/
def g (θ : ℝ) : ℝ := cos θ + θ / sin θ * exp (θ * (cos θ / sin θ))

theorem D_le_g {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : D θ ≤ g θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hwpos : 0 < w θ := by simp only [w]; positivity
  have hw1 : w θ < 1 := by
    have := lt_tan h0 h1
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    simp only [w]
    rw [← mul_div_assoc, div_lt_one hs]
    linarith
  have := cube_le hwpos.le hw1.le
  have h3 : 0 < w θ ^ 3 := by positivity
  simp only [D, g]
  have : (exp (w θ) - 1) / cos θ ≤ θ / sin θ * exp (θ * (cos θ / sin θ)) := by
    rw [div_le_iff₀ hc]
    have : θ / sin θ * exp (θ * (cos θ / sin θ)) * cos θ = w θ * exp (w θ) := by
      simp only [w]; ring
    rw [this]
    nlinarith
  linarith

theorem continuousAt_g : ContinuousAt g (π / 2) := by
  have hs : sin (π / 2) ≠ 0 := by simp
  unfold g
  have hc := continuous_cos.continuousAt (x := π / 2)
  have hsn := continuous_sin.continuousAt (x := π / 2)
  exact hc.add ((continuousAt_id.div hsn hs).mul
    (continuous_exp.continuousAt.comp (continuousAt_id.mul (hc.div hsn hs))))

theorem exists_D_lt_two : ∃ θ ∈ Ioo (π / 4) (π / 2), D θ < 2 := by
  have hg : g (π / 2) < 2 := by
    simp [g]
    linarith [pi_lt_four]
  have hev : ∀ᶠ θ in 𝓝 (π / 2), g θ < 2 := continuousAt_g.eventually (gt_mem_nhds hg)
  have hlt : π / 4 < π / 2 := by linarith [pi_pos]
  obtain ⟨θ, hθg, hθ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hlt)).exists
  exact ⟨θ, hθ, (D_le_g (by linarith [pi_pos, hθ.1]) hθ.2).trans_lt hθg⟩

/-- Existence of a root of `PhiStarSpec` in `(π/4, π/2)`. -/
theorem exists_phiStarSpec : ∃ x ∈ Ioo (π / 4) (π / 2), PhiStarSpec x := by
  obtain ⟨θ₁, hθ₁, hD₁⟩ := exists_D_lt_two
  have hcont : ContinuousOn D (Icc (π / 4) θ₁) := by
    intro x hx
    exact (continuousAt_D (by linarith [pi_pos, hx.1]) (by linarith [hx.2, hθ₁.2])).continuousWithinAt
  obtain ⟨x, hx, hDx⟩ := intermediate_value_Ioo' hθ₁.1.le hcont ⟨hD₁, two_lt_D_pi_div_four⟩
  refine ⟨x, ⟨hx.1, hx.2.trans hθ₁.2⟩, (phiStarSpec_iff_D x).mpr
    ⟨by linarith [pi_pos, hx.1], hx.2.trans hθ₁.2, hDx⟩⟩

end PhiStar

open PhiStar

/-- The critical-angle equation has exactly one solution in `(0, π/2)` (Lemma 8.6.1). -/
theorem phiStar_existsUnique : ∃! x : ℝ, PhiStarSpec x := by
  obtain ⟨x, -, hx⟩ := exists_phiStarSpec
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [phiStarSpec_iff_D] at hx hy
  exact D_strictAntiOn.injOn ⟨hy.1, hy.2.1⟩ ⟨hx.1, hx.2.1⟩ (hy.2.2.trans hx.2.2.symm)

/-- `φStar` satisfies its defining specification (unconditionally). -/
theorem phiStarSpec_φStar_unconditional : PhiStarSpec φStar :=
  Classical.epsilon_spec phiStar_existsUnique.exists

theorem φStar_pos' : 0 < φStar := phiStarSpec_φStar_unconditional.1

theorem φStar_lt_pi_div_two' : φStar < π / 2 := phiStarSpec_φStar_unconditional.2.1

theorem D_φStar : D φStar = 2 :=
  ((phiStarSpec_iff_D _).mp phiStarSpec_φStar_unconditional).2.2

/-- Every solution of `PhiStarSpec` equals `φStar`. -/
theorem eq_φStar_of_phiStarSpec {x : ℝ} (h : PhiStarSpec x) : x = φStar :=
  phiStar_existsUnique.unique h phiStarSpec_φStar_unconditional

/-- Lemma 8.6.1: `ζ > 0` on `(0, φStar)`. -/
theorem zeta_pos_of_lt (x : ℝ) (h0 : 0 < x) (h : x < φStar) :
    0 < x * (cos x / sin x) - log (1 + 2 * cos x - cos x ^ 2) := by
  have h1 : x < π / 2 := h.trans φStar_lt_pi_div_two'
  rw [← zeta_eq, zeta_pos_iff h0 h1, ← D_φStar]
  exact D_strictAntiOn ⟨h0, h1⟩ ⟨φStar_pos', φStar_lt_pi_div_two'⟩ h

/-- Lemma 8.6.1: `ζ < 0` on `(φStar, π/2)`. -/
theorem zeta_neg_of_gt (x : ℝ) (h : φStar < x) (h1 : x < π / 2) :
    x * (cos x / sin x) - log (1 + 2 * cos x - cos x ^ 2) < 0 := by
  have h0 : 0 < x := φStar_pos'.trans h
  rw [← zeta_eq, zeta_neg_iff h0 h1, ← D_φStar]
  exact D_strictAntiOn ⟨φStar_pos', φStar_lt_pi_div_two'⟩ ⟨h0, h1⟩ h

/-- `π/4 < φStar`. -/
theorem pi_div_four_lt_φStar : π / 4 < φStar := by
  obtain ⟨x, hx, hspec⟩ := exists_phiStarSpec
  rw [← eq_φStar_of_phiStarSpec hspec]
  exact hx.1

end AngledSofa
