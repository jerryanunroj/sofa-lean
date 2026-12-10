import SofaProof.ObtuseFive.GSimpleTestA

/-!
# The last test inequality of Lemma A.2.1 at the Gerver roots (Lemma 16.4.2)

The proof of Lemma 16.4.2 checks `𝒱_D + (u/v) 𝒱_T < 0` ("For the last inequality, add the
two projections before estimating them"): with the response `q = ∂_d F`,
`𝒱_T + 𝒱_D = ∫_ψ^χ q (sin (x + φ) - sin (θ - x - φ)) - s`. The bracket is odd about
`x + φ = θ/2`; its positive part has integral at most `2 cos(θ/2)(1 - cos(θ/2)) ≤ 1/2`, and
`0 < q ≤ (1 + (ψ - φ)/(2s))/s < 2s`. Hence `𝒱_T + 𝒱_D < 0`. Since `𝒱_D < 0` and
`0 < u/v < 1`, the combination is negative.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase

/-- **The last test inequality of Lemma A.2.1 at every Gerver root over `[π/2, θ₂)`**:
`𝒱_D + (u/v) 𝒱_T < 0` (proof of Lemma 16.4.2). -/
theorem gerver_testV {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) + dOf θ φ ψ / bOf θ φ ψ * TdOf θ φ ψ < 0 := by
  obtain ⟨hu1, hv1⟩ := gerver_u_lt_v hθ hroot
  obtain ⟨-, -, -, hd0, hb0⟩ := gerver_root_facts hθ hroot
  obtain ⟨hs9, hch, hc35, hc0⟩ := trig_θ₂ hθ
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hs : 0 < sin θ := by linarith
  have hψ' : ψ ≤ θ - ψ := by linarith
  set q : ℝ → ℝ := fun x => Fx θ φ ψ 1 x - Fx θ φ ψ 0 x with hq
  have hqc : Continuous q := continuous_qd θ φ ψ
  set P := 1 + (ψ - φ) / (2 * sin θ) with hP
  have hqb : ∀ x ∈ Icc ψ (θ - φ), 0 < q x ∧ q x ≤ P / sin θ := fun x hx =>
    qd_bounds hs hc0 hφψ.le (by linarith) hx.1 hx.2
  have hTd := TdOf_eq_integral hs.ne' hφψ.le hψ'
  have hNd := NdOf_eq_integral hs.ne' hφψ.le hψ'
  set Is := ∫ x in ψ..θ - φ, q x * sin (x + φ) with hIs
  set Ic := ∫ x in ψ..θ - φ, q x * cos (x + φ) with hIc
  set J := ∫ x in ψ..θ - φ, q x * sin (θ - φ - x) with hJ
  have hJe : J = sin θ * Ic - cos θ * Is := by
    rw [hJ, hIc, hIs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show θ - φ - x = θ - (x + φ) by ring, sin_sub]; ring
  have hVD : cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ = -J := by
    rw [hTd, hNd, hJe]; ring
  -- `𝒱_D < 0`
  have hJpos : 0 < J := by
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => mul_pos (hqb x ⟨hx.1.le, hx.2.le⟩).1
        (sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, pi_pos]))) (by linarith)
  -- `𝒱_T + 𝒱_D < 0`
  set w : ℝ → ℝ := fun x => sin (x + φ) - sin (θ - φ - x) with hw
  have hwc : Continuous w := by fun_prop
  have hw_eq : ∀ x, w x = 2 * cos (θ / 2) * sin (x + φ - θ / 2) := by
    intro x
    have e1 : sin (x + φ) = sin (θ / 2) * cos (x + φ - θ / 2) + cos (θ / 2) * sin (x + φ - θ / 2) := by
      rw [← sin_add]; congr 1; ring
    have e2 : sin (θ - φ - x) = sin (θ / 2) * cos (x + φ - θ / 2) - cos (θ / 2) * sin (x + φ - θ / 2) := by
      rw [← sin_sub]; congr 1; ring
    simp only [hw]; rw [e1, e2]; ring
  have hsum : TdOf θ φ ψ + (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) =
      (∫ x in ψ..θ - φ, q x * w x) - sin θ := by
    rw [hVD, hTd]
    have : (∫ x in ψ..θ - φ, q x * w x) = Is - J := by
      rw [hIs, hJ, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hw]; ring
    rw [this]; ring
  -- split at `m = max ψ (θ/2 - φ)`
  set m := max ψ (θ / 2 - φ) with hm
  have hm1 : ψ ≤ m := le_max_left _ _
  have hm2 : θ / 2 - φ ≤ m := le_max_right _ _
  have hm3 : m ≤ θ - φ := max_le (by linarith) (by linarith)
  have hsplit : (∫ x in ψ..θ - φ, q x * w x) =
      (∫ x in ψ..m, q x * w x) + ∫ x in m..θ - φ, q x * w x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hcθ : 0 < cos (θ / 2) := by linarith
  have hfirst : (∫ x in ψ..m, q x * w x) ≤ 0 := by
    rcases le_total ψ (θ / 2 - φ) with h | h
    · have hm' : m = θ / 2 - φ := max_eq_right h
      have := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => q x * w x)
        (g := fun _ => (0 : ℝ)) hm1 (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((continuous_const (y := (0 : ℝ))).intervalIntegrable _ _) fun x hx => by
          have hq0 := (hqb x ⟨hx.1, by linarith [hx.2]⟩).1
          have : w x ≤ 0 := by
            rw [hw_eq]
            have : sin (x + φ - θ / 2) ≤ 0 :=
              sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
            nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos hq0.le this
      simpa using this
    · have hm' : m = ψ := max_eq_left h
      rw [hm', intervalIntegral.integral_same]
  have hsecond : (∫ x in m..θ - φ, q x * w x) ≤ P / sin θ * (1 / 2) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => q x * w x)
      (g := fun x => P / sin θ * w x) hm3 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => by
        have hqx := hqb x ⟨by linarith [hx.1], hx.2⟩
        have : 0 ≤ w x := by
          rw [hw_eq]
          have : 0 ≤ sin (x + φ - θ / 2) :=
            sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
          positivity
        exact mul_le_mul_of_nonneg_right hqx.2 this
    have h2 : (∫ x in m..θ - φ, P / sin θ * w x) = P / sin θ * ∫ x in m..θ - φ, w x :=
      intervalIntegral.integral_const_mul _ _
    have h3 : (∫ x in m..θ - φ, w x) =
        (-cos ((θ - φ) + φ) - cos (θ - φ - (θ - φ))) - (-cos (m + φ) - cos (θ - φ - m)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => -cos (x + φ) - cos (θ - φ - x)) (fun x _ => ?_)
        (hwc.intervalIntegrable _ _)
      have a := ((hasDerivAt_id x).add_const φ).cos
      have b := ((hasDerivAt_id x).const_sub (θ - φ)).cos
      refine (a.neg.sub b).congr_deriv ?_
      simp only [hw, id]; ring
    have h4 : (∫ x in m..θ - φ, w x) ≤ 1 / 2 := by
      rw [h3, show θ - φ + φ = θ by ring, sub_self, cos_zero]
      have e1 : cos (m + φ) = cos (θ / 2) * cos (m + φ - θ / 2) - sin (θ / 2) * sin (m + φ - θ / 2) := by
        rw [← cos_add]; congr 1; ring
      have e2 : cos (θ - φ - m) = cos (θ / 2) * cos (m + φ - θ / 2) + sin (θ / 2) * sin (m + φ - θ / 2) := by
        rw [← cos_sub]; congr 1; ring
      have e : cos (m + φ) + cos (θ - φ - m) = 2 * cos (θ / 2) * cos (m + φ - θ / 2) := by
        rw [e1, e2]; ring
      have hcl := cos_le_one (m + φ - θ / 2)
      have h2c : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
        have := cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        exact this
      nlinarith [sq_nonneg (cos (θ / 2) - 1 / 2)]
    have hP0 : 0 ≤ P / sin θ := div_nonneg (by positivity) hs.le
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left h4 hP0
    linarith
  have hP2 : P / sin θ * (1 / 2) < sin θ := by
    have hl : (ψ - φ) / (2 * sin θ) < 0.57 := by
      rw [div_lt_iff₀ (by positivity)]
      have := pi_lt_d2
      linarith
    have hss : 0.87 < sin θ * sin θ := by nlinarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, hP]
    linarith
  have hTV : TdOf θ φ ψ + (cos θ * TdOf θ φ ψ - sin θ * NdOf θ φ ψ) < 0 := by
    rw [hsum, hsplit]; linarith
  -- `0 < u/v < 1`
  have hdb : dOf θ φ ψ / bOf θ φ ψ < 1 := by rw [div_lt_one hb0]; linarith
  have hdb0 : 0 < dOf θ φ ψ / bOf θ φ ψ := div_pos hd0 hb0
  rw [hVD]
  rw [hVD] at hTV
  rcases le_total (TdOf θ φ ψ) 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos hdb0.le h
    linarith
  · have := mul_le_mul_of_nonneg_right hdb.le h
    linarith

end AngledSofa.ObtuseFive
