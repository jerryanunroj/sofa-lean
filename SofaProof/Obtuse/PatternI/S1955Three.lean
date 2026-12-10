import SofaProof.Obtuse.PatternI.S1959Defs
import SofaProof.Obtuse.PatternI.S1961PhiG
import SofaProof.Obtuse.PatternI.Ch20ThetaPlus
import SofaProof.Theta3.Basic

/-!
# Lemma 19.5.5 on the three-phase range `θ₂ ≤ θ ≤ θ_c`

On the three-phase range the reference cut is the switching angle `φ_G = t₁` of the
three-phase sofa. The proof of Lemma 19.5.5 uses only the bound (15.20),
`δ/2 < t₁ < δ` with `δ = θ − π/2` (`t₁_bounds1520`), and the bounds (15.27).

* (15.20), upper bound: the incoming equation `F_U(t₁) = 0` with `F_u(t) = b cos t − u s sin t − ½`
  and the matched speed `U > 1` (`Theta3.one_lt_Fu`), while `F_1(δ) = (s − 1)/2 < 0`.
* (15.20), lower bound: for `θ ≥ θ₂` we have `U ≤ 2` (`m₂ ≥ 0`, Theorem 13.6.1(b)), so
  `F₂(t₁) ≤ 0`, while `2 F₂(δ/2) = 4 sin³ w − (1 − cos w) > 0` at `w = δ/2` because
  `4 sin w (1 + cos w) ≥ 4|c| > 1`.

Then `H = max(H₀, θ − 2t₁) = H₀ = π/2`, `λ H₀ ≤ P` since `cot` decreases and `θ ≤ θ_c < θ₊`,
the remaining angle is `δ − t₁ < δ/2 < π/6`, and `φ_G > δ` never happens.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set ThreePhaseMatch Theta3

/-- `θ_c` lies in the three-phase range `[arccos (−1/3), arccos (−4/5)]`. -/
theorem θc_mem_range1955 : θc ∈ threePhaseRange := θc_mem ThreePhaseMatch.g3StrictAnti

/-- `θ₂ > π/2`. -/
theorem pi_div_two_lt_θ₂_1955 : π / 2 < θ₂ := arccos_third_bounds.1.trans θ₂_bounds.1

/-- **(15.20)**: for `θ₂ ≤ θ ≤ θ_c`, the switching angle satisfies `δ/2 < t₁ < δ`, with
`δ = θ − π/2`. -/
theorem t₁_bounds1520 {θ : ℝ} (hθ2 : θ₂ ≤ θ) (hθc : θ ≤ θc) :
    (θ - π / 2) / 2 < threePhaseAngle θ ∧ threePhaseAngle θ < θ - π / 2 := by
  have hR := mem_range_bounds θc_mem_range1955
  have hθ1 : π / 2 < θ := pi_div_two_lt_θ₂_1955.trans_le hθ2
  have hπ : θ < π := hθc.trans_lt hR.2.1
  have hr := root_mem hθ1 hπ
  set t₁ := threePhaseAngle θ with ht₁
  have hs := sin_pos' hθ1 hπ
  have hb := bb_pos hθ1 hπ
  have hpi := pi_pos
  -- trigonometry at `δ = 2w`
  set w := (θ - π / 2) / 2 with hw
  have hθw : θ = 2 * w + π / 2 := by rw [hw]; ring
  have hsθ : sin θ = cos (2 * w) := by rw [hθw, sin_add_pi_div_two]
  have hcθ : cos θ = -sin (2 * w) := by rw [hθw, cos_add_pi_div_two]
  have hw0 : 0 < w := by rw [hw]; linarith
  have hwπ : w < π / 4 := by rw [hw]; linarith
  have hSw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw0 (by linarith)
  have hCw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hCw1 : cos w ≤ 1 := cos_le_one w
  have hpy := sin_sq_add_cos_sq w
  have h2s : sin (2 * w) = 2 * sin w * cos w := sin_two_mul w
  have h2c : cos (2 * w) = 1 - 2 * sin w ^ 2 := by rw [cos_two_mul]; linarith
  refine ⟨?_, ?_⟩
  · -- lower bound: `F₂(t₁) ≤ 0 < F₂(w)`
    have hmem : θ ∈ threePhaseRange := ⟨(θ₂_bounds.1.le.trans hθ2), hθc.trans θc_mem_range1955.2⟩
    have hm2 : 0 ≤ m₂ θ := by
      rcases eq_or_lt_of_le hθ2 with e | e
      · rw [← e, m₂_θ₂]
      · exact (m₂_pos_of_gt hmem e).le
    have hF₁ : F₂ θ t₁ ≤ 0 := by
      have e := one_sub_G_mul hθ1 hπ hr.1 (by linarith [hr.2])
      have hσ : 0 < sin θ * sin t₁ := mul_pos hs (sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2]))
      have : 0 ≤ sin θ * sin t₁ * m₂ θ := mul_nonneg hσ.le hm2
      unfold m₂ at this
      rw [← ht₁] at this
      linarith
    have hc3 : -cos θ ≥ 1 / 3 := by linarith [(mem_range_bounds hmem).2.2.2]
    have hkey : 1 < 4 * sin w * (1 + cos w) := by
      rw [hcθ, h2s] at hc3
      nlinarith [mul_nonneg hSw.le (sub_nonneg.mpr hCw1)]
    have hFw : 0 < F₂ θ w := by
      have hpos : 0 < (1 + cos w) * F₂ θ w := by
        unfold F₂ bb
        rw [hsθ, hcθ, h2s, h2c]
        have hS2 : 0 < sin w ^ 2 := by positivity
        nlinarith [mul_pos hS2 (show 0 < 4 * sin w * (1 + cos w) - 1 by linarith)]
      exact pos_of_mul_pos_right hpos (by linarith)
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn ⟨hr.1.le, by linarith [hr.2]⟩
      ⟨hw0.le, by linarith⟩ hle
    linarith
  · -- upper bound: `F_1(t₁) > 0 > F_1(δ)`
    have hF := one_lt_Fu hθ1 hπ
    have hδ : Fu 1 θ (θ - π / 2) < 0 := by
      have e1 : cos (θ - π / 2) = sin θ := by rw [cos_sub_pi_div_two]
      have e2 : sin (θ - π / 2) = -cos θ := by rw [sin_sub_pi_div_two]
      unfold Fu bb
      rw [e1, e2]
      have hs1 : sin θ < 1 := by
        have := sin_sq_add_cos_sq θ
        have := cos_neg' hθ1 hπ
        nlinarith
      nlinarith
    by_contra hle
    push Not at hle
    have := (Fu_strictAntiOn hs hb zero_le_one).antitoneOn ⟨by linarith, by linarith⟩
      ⟨hr.1.le, by linarith [hr.2]⟩ hle
    linarith

/-- `cot` comparison with `θ₊`: for `π/2 < θ ≤ θ_c`, `λ = |c|/s ≤ h₊ / sin θ₊`. -/
theorem lam_le_thetaPlus1955 {θ : ℝ} (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) :
    |cos θ| / sin θ ≤ (√3 - 1) / sin thetaPlus := by
  have hR := mem_range_bounds θc_mem_range1955
  have hθp := θc_lt_thetaPlus
  have hpi := pi_pos
  have hp1 : thetaPlus ≤ π := arccos_le_pi _
  have h3 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcp : cos thetaPlus = -(√3 - 1) := cos_arccos (by linarith) (by linarith)
  have hθπ : θ < π := hθc.trans_lt hR.2.1
  have hcos : cos thetaPlus ≤ cos θ :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) hp1 (hθc.trans hθp.le)
  have hc0 : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
  have hsp : 0 < sin thetaPlus := by
    rw [sin_thetaPlus]; exact Real.sqrt_pos.mpr (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have hsin : sin thetaPlus ≤ sin θ := by
    rw [← sin_pi_sub θ, ← sin_pi_sub thetaPlus]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθc.trans hθp.le])
  rw [abs_of_neg hc0]
  exact div_le_div₀ (by linarith) (by linarith) hsp hsin

/-- `capPI > 2/3`. -/
theorem two_thirds_lt_capPI : 2 / 3 < capPI := by
  have hpi := pi_gt_three
  have h3 : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsp : 0 < sin thetaPlus := by
    rw [sin_thetaPlus]; exact Real.sqrt_pos.mpr (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have hs1 : sin thetaPlus ≤ 1 := sin_le_one _
  unfold capPI
  rw [lt_div_iff₀ hsp]
  nlinarith

/-- **Lemma 19.5.5 on the three-phase range** `θ₂ ≤ θ ≤ θ_c`, at `φ_G = t₁`. -/
theorem phiGFacts1959_three {θ : ℝ} (hθ2 : θ₂ ≤ θ) (hθc : θ ≤ θc) :
    PhiGFacts1959 θ (threePhaseAngle θ) := by
  have hR := mem_range_bounds θc_mem_range1955
  have hθ1 : π / 2 < θ := pi_div_two_lt_θ₂_1955.trans_le hθ2
  have hπ : θ < π := hθc.trans_lt hR.2.1
  have hr := root_mem hθ1 hπ
  obtain ⟨hlo, hhi⟩ := t₁_bounds1520 hθ2 hθc
  have hH : max (π / 2) (θ - 2 * threePhaseAngle θ) = π / 2 := max_eq_left (by linarith)
  -- `θ < 5π/6` from `cos θ ≥ −4/5 > −√3/2`
  have h56 : θ < 5 * π / 6 := by
    by_contra hle
    push Not at hle
    have hcθ : -(4 / 5) ≤ cos θ := by
      have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) hθc
      linarith [hR.2.2.1]
    have hc56 : cos θ ≤ cos (5 * π / 6) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hπ.le hle
    have e : cos (5 * π / 6) = -(√3 / 2) := by
      rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
    have h3 : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  refine ⟨hr.1, hr.2, ?_, by linarith, fun h => absurd h (not_lt.mpr hhi.le)⟩
  rw [hH]
  refine ⟨le_rfl, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩
  · rw [sub_self]
    exact div_nonneg (le_min (sq_nonneg _) (by linarith)) (by norm_num)
  · have := lam_le_thetaPlus1955 hθ1 hθc
    have hpi := pi_pos
    unfold capPI
    calc |cos θ| / sin θ * (π / 2) ≤ (√3 - 1) / sin thetaPlus * (π / 2) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = π / 2 * (√3 - 1) / sin thetaPlus := by ring

end AngledSofa.Obtuse.PatternI
