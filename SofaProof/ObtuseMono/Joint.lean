import SofaProof.AcuteMono.AreaCont

/-!
# Joint continuity of the five-phase frame in the parameters and the time

For `q = (θ, φ, ψ, λ)` with `0 < θ < π`, the outer corner `(Y1, Y2)` of the five-phase motion
with arm `armQ q` is Lipschitz in the time `t`, uniformly for `q` near `q₀`, and continuous
in `q` at a fixed time (`AcuteMono.continuousAt_Y1`).  Hence it is jointly continuous in
`(q, t)`, and so are the two wall functionals `aval` and `bval` at a fixed point.

This is the analytic input for the right limit of the obtuse five-phase area at `π / 2`
(`ObtuseMono.RightLimit`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa AcuteMono

/-- A family of functions of time that is continuous in the parameter at `t₀` and
Lipschitz in time uniformly near `q₀` is jointly continuous at `(q₀, t₀)`. -/
theorem continuousAt_uncurry_of_lip {F : Par → ℝ → ℝ} {q₀ : Par} {t₀ : ℝ}
    (hc : ContinuousAt (fun q => F q t₀) q₀)
    (hL : ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ s t, |s| ≤ 5 → |t| ≤ 5 → |F q s - F q t| ≤ C * |s - t|)
    (ht₀ : |t₀| < 5) : ContinuousAt (fun z : Par × ℝ => F z.1 z.2) (q₀, t₀) := by
  obtain ⟨C, hC⟩ := hL
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  have h1 : ∀ᶠ z : Par × ℝ in 𝓝 (q₀, t₀), dist (F z.1 t₀) (F q₀ t₀) < ε / 2 :=
    (continuous_fst.tendsto (q₀, t₀)).eventually (Metric.continuousAt_iff'.mp hc _ (half_pos hε))
  have h2 : ∀ᶠ z : Par × ℝ in 𝓝 (q₀, t₀), ∀ s t, |s| ≤ 5 → |t| ≤ 5 →
      |F z.1 s - F z.1 t| ≤ C * |s - t| :=
    (continuous_fst.tendsto (q₀, t₀)).eventually hC
  have h3 : ∀ᶠ z : Par × ℝ in 𝓝 (q₀, t₀), |z.2 - t₀| < ε / 2 / (|C| + 1) := by
    have : ∀ᶠ t in 𝓝 t₀, |t - t₀| < ε / 2 / (|C| + 1) := by
      have := Metric.ball_mem_nhds t₀ (div_pos (half_pos hε) hC1)
      filter_upwards [this] with t ht
      rwa [Metric.mem_ball, Real.dist_eq] at ht
    exact (continuous_snd.tendsto (q₀, t₀)).eventually this
  have h4 : ∀ᶠ z : Par × ℝ in 𝓝 (q₀, t₀), |z.2| ≤ 5 := by
    have : ∀ᶠ t in 𝓝 t₀, |t| ≤ 5 :=
      (continuous_abs.continuousAt.eventually (Iic_mem_nhds ht₀))
    exact (continuous_snd.tendsto (q₀, t₀)).eventually this
  filter_upwards [h1, h2, h3, h4] with z e1 e2 e3 e4
  rw [Real.dist_eq] at e1 ⊢
  have e5 := e2 z.2 t₀ e4 ht₀.le
  have e6 : C * |z.2 - t₀| ≤ (|C| + 1) * |z.2 - t₀| :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (abs_nonneg _)
  have e7 : (|C| + 1) * |z.2 - t₀| < ε / 2 := by
    rw [lt_div_iff₀ hC1] at e3; linarith
  calc |F z.1 z.2 - F q₀ t₀| ≤ |F z.1 z.2 - F z.1 t₀| + |F z.1 t₀ - F q₀ t₀| := abs_sub_le _ _ _
    _ < ε := by linarith

section Point

variable {q₀ : Par} (hq₀ : 0 < q₀.1 ∧ q₀.1 < π)
include hq₀

theorem lip_primitive {g : Par → ℝ → ℝ} (hg : EvB q₀ g)
    (hi : ∀ q a b, IntervalIntegrable (g q) volume a b) :
    ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ s t, |s| ≤ 5 → |t| ≤ 5 →
      |(∫ x in (0 : ℝ)..s, g q x) / sin q.1 - (∫ x in (0 : ℝ)..t, g q x) / sin q.1| ≤
        C * |s - t| := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := evB_inv_sin hq₀
  refine ⟨D * C, ?_⟩
  filter_upwards [hC, hD] with q hq hq' s t hs ht
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hq' 0 (by norm_num))
  rw [← sub_div, intervalIntegral.integral_interval_sub_left (hi q 0 s) (hi q 0 t), div_eq_mul_inv,
    abs_mul]
  have h1 := norm_intervalIntegral_le_of_bound hq ht hs
  rw [Real.norm_eq_abs] at h1
  have h2 := hq' 0 (by norm_num)
  calc |∫ x in t..s, g q x| * |(sin q.1)⁻¹| ≤ (C * |s - t|) * D :=
        mul_le_mul h1 h2 (abs_nonneg _) (by
          have := (abs_nonneg _).trans (hq 0 (by norm_num)); positivity)
    _ = D * C * |s - t| := by ring

theorem lip_Y1 : ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ s t, |s| ≤ 5 → |t| ≤ 5 →
    |Y1 q.1 (armQ q) s - Y1 q.1 (armQ q) t| ≤ C * |s - t| := by
  obtain ⟨C, hC⟩ := lip_primitive hq₀ (evB_y1d hq₀) intervalIntegrable_y1d
  refine ⟨C, hC.mono fun q h s t hs ht => ?_⟩
  rw [Y1_eq', Y1_eq', show ∀ a b c : ℝ, a - b - (a - c) = -(b - c) by intros; ring, abs_neg]
  exact h s t hs ht

theorem lip_Y2 : ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ s t, |s| ≤ 5 → |t| ≤ 5 →
    |Y2 q.1 (armQ q) s - Y2 q.1 (armQ q) t| ≤ C * |s - t| := by
  obtain ⟨C, hC⟩ := lip_primitive hq₀ (evB_y2d hq₀) intervalIntegrable_y2d
  refine ⟨C, hC.mono fun q h s t hs ht => ?_⟩
  rw [Y2_eq', Y2_eq', show ∀ a b c : ℝ, a + b - (a + c) = b - c by intros; ring]
  exact h s t hs ht

variable {t₀ : ℝ} (ht₀ : |t₀| < 5)
include ht₀

/-- **The outer corner is jointly continuous** in the parameters and the time. -/
theorem continuousAt_Y1_joint :
    ContinuousAt (fun z : Par × ℝ => Y1 z.1.1 (armQ z.1) z.2) (q₀, t₀) :=
  continuousAt_uncurry_of_lip (F := fun q t => Y1 q.1 (armQ q) t)
    (continuousAt_Y1 hq₀ (u := fun _ => t₀) continuousAt_const ht₀) (lip_Y1 hq₀) ht₀

theorem continuousAt_Y2_joint :
    ContinuousAt (fun z : Par × ℝ => Y2 z.1.1 (armQ z.1) z.2) (q₀, t₀) :=
  continuousAt_uncurry_of_lip (F := fun q t => Y2 q.1 (armQ q) t)
    (continuousAt_Y2 hq₀ (u := fun _ => t₀) continuousAt_const ht₀) (lip_Y2 hq₀) ht₀

theorem continuousAt_aval_joint (x y : ℝ) :
    ContinuousAt (fun z : Par × ℝ => aval z.1.1 (armQ z.1) z.2 x y) (q₀, t₀) := by
  have h1 := continuousAt_Y1_joint hq₀ ht₀
  have h2 := continuousAt_Y2_joint hq₀ ht₀
  unfold aval
  fun_prop

theorem continuousAt_bval_joint (x y : ℝ) :
    ContinuousAt (fun z : Par × ℝ => bval z.1.1 (armQ z.1) z.2 x y) (q₀, t₀) := by
  have h1 := continuousAt_Y1_joint hq₀ ht₀
  have h2 := continuousAt_Y2_joint hq₀ ht₀
  unfold bval
  fun_prop

end Point

end AngledSofa.ObtuseMono
