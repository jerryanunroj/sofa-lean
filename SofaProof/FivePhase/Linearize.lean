import Mathlib

/-!
# Crossing direction from a linearization

If `N` and `T` are differentiable at a common zero `p₀` of the plane, `∂_φ T ≠ 0`, and the
derivative of `N` along the curve `T = 0`, `(N_ψ T_φ - N_φ T_ψ) / T_φ`, is positive, then near
`p₀` every zero of `T` with `ψ < ψ₀` has `N < 0` and every zero with `ψ > ψ₀` has `N > 0`.
This is the local part of Step 5 of Section A.2.1 (no implicit function theorem is needed).
-/

namespace AngledSofa.FivePhase

theorem clm_apply_prod (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have e : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem crossing_of_hasFDerivAt {N T : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {N' T' : ℝ × ℝ →L[ℝ] ℝ}
    (hN : HasFDerivAt N N' p₀) (hT : HasFDerivAt T T' p₀) (hN0 : N p₀ = 0) (hT0 : T p₀ = 0)
    (ha : T' (1, 0) ≠ 0)
    (hJ : 0 < (N' (0, 1) * T' (1, 0) - N' (1, 0) * T' (0, 1)) / T' (1, 0)) :
    ∃ ε > 0, ∀ p : ℝ × ℝ, |p.1 - p₀.1| < ε → |p.2 - p₀.2| < ε → T p = 0 →
      (p.2 < p₀.2 → N p < 0) ∧ (p₀.2 < p.2 → 0 < N p) := by
  set a := T' (1, 0)
  set b := T' (0, 1)
  set α := N' (1, 0)
  set β := N' (0, 1)
  set J := (β * a - α * b) / a with hJdef
  have haa : 0 < |a| := abs_pos.mpr ha
  set K := 2 * |b| / |a| + 1 with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ 2 * |b| / |a| := by positivity
                         linarith
  set A := K * (1 + |α| / |a|) with hA
  have hA0 : 0 < A := by have : 0 ≤ |α| / |a| := by positivity
                         positivity
  set c := min (|a| / 2) (J / (2 * A)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hca : c ≤ |a| / 2 := min_le_left _ _
  have hcA : c * A < J := by
    have : c ≤ J / (2 * A) := min_le_right _ _
    calc c * A ≤ J / (2 * A) * A := by gcongr
      _ = J / 2 := by field_simp
      _ < J := by linarith
  have hN1 := hN.isLittleO.def hc0
  have hT1 := hT.isLittleO.def hc0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hN1.and hT1)
  refine ⟨ε, hε, fun p h1 h2 hTp => ?_⟩
  set x := p.1 - p₀.1
  set y := p.2 - p₀.2
  have hdist : dist p p₀ < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
  obtain ⟨hNp, hTp'⟩ := hball hdist
  have hsub : p - p₀ = (x, y) := rfl
  have hnorm : ‖((x, y) : ℝ × ℝ)‖ = max |x| |y| := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hsub, clm_apply_prod, hnorm, hT0, hTp, Real.norm_eq_abs] at hTp'
  rw [hsub, clm_apply_prod, hnorm, hN0, Real.norm_eq_abs] at hNp
  simp only [sub_zero, zero_sub, abs_neg] at hTp' hNp
  -- `|a x + b y| ≤ c ‖Δ‖`
  have hmax : max |x| |y| ≤ |x| + |y| := max_le (by linarith [abs_nonneg y]) (by linarith [abs_nonneg x])
  have hx : |x| ≤ K * |y| := by
    have e1 : |a| * |x| ≤ |b| * |y| + |x * a + y * b| := by
      have : a * x = (x * a + y * b) - b * y := by ring
      calc |a| * |x| = |a * x| := (abs_mul a x).symm
        _ = |(x * a + y * b) - b * y| := by rw [this]
        _ ≤ |x * a + y * b| + |b * y| := abs_sub _ _
        _ = |b| * |y| + |x * a + y * b| := by rw [abs_mul]; ring
    have e2 : |a| * |x| ≤ |b| * |y| + c * (|x| + |y|) := by
      have := mul_le_mul_of_nonneg_left hmax hc0.le
      linarith
    have e3 : |a| / 2 * |x| ≤ (|b| + |a| / 2) * |y| := by
      have := mul_le_mul_of_nonneg_right hca (abs_nonneg x)
      have := mul_le_mul_of_nonneg_right hca (abs_nonneg y)
      nlinarith
    rw [hK]
    have : |x| ≤ (|b| + |a| / 2) * |y| / (|a| / 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc |x| ≤ (|b| + |a| / 2) * |y| / (|a| / 2) := this
      _ = (2 * |b| / |a| + 1) * |y| := by field_simp
  have hΔ : max |x| |y| ≤ K * |y| := max_le hx (by nlinarith [abs_nonneg y])
  -- `N p = J y + r` with `|r| ≤ c A |y|`
  have hsplit : x * α + y * β = α / a * (x * a + y * b) + J * y := by
    rw [hJdef]; field_simp; ring
  have hr : |N p - J * y| ≤ c * A * |y| := by
    have e1 : N p - J * y = (N p - (x * α + y * β)) + α / a * (x * a + y * b) := by
      rw [hsplit]; ring
    have e2 : |α / a * (x * a + y * b)| ≤ |α| / |a| * (c * (K * |y|)) := by
      rw [abs_mul, abs_div]
      gcongr
      exact hTp'.trans (mul_le_mul_of_nonneg_left hΔ hc0.le)
    have e3 : |N p - (x * α + y * β)| ≤ c * (K * |y|) :=
      hNp.trans (mul_le_mul_of_nonneg_left hΔ hc0.le)
    rw [e1]
    calc _ ≤ |N p - (x * α + y * β)| + |α / a * (x * a + y * b)| := abs_add_le _ _
      _ ≤ c * (K * |y|) + |α| / |a| * (c * (K * |y|)) := add_le_add e3 e2
      _ = c * A * |y| := by rw [hA]; ring
  have hJ0 : 0 < J := hJ
  constructor
  · intro hy
    have hy' : y < 0 := by simp only [y]; linarith
    rw [abs_of_neg hy'] at hr
    have := (abs_le.mp hr).2
    nlinarith
  · intro hy
    have hy' : 0 < y := by simp only [y]; linarith
    rw [abs_of_pos hy'] at hr
    have := (abs_le.mp hr).1
    nlinarith

end AngledSofa.FivePhase
