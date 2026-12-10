import Mathlib

/-!
# Real analytic dependence of integrals on parameters

Mathlib has no theorem on the analyticity of parametric integrals. This file proves one, for real
analytic integrands on `S × ℝ` and real analytic limits:

* `hasFPowerSeriesOnBall_scale`: if `G` has the power series `p` on a ball around `0` in `W × ℝ`,
  then `v ↦ ∫₀¹ G (v.1, s v.2) ds` has the power series `scaleSeries p` (the average over
  `s ∈ [0, 1]` of the terms `p n` composed with `(h, x) ↦ (h, s x)`) on the same ball;
* `analyticAt_primitive_local`: if `F` is analytic at `(w₀, x₀)`, then
  `(w, x) ↦ ∫_{x₀}^x F (w, t) dt = (x - x₀) ∫₀¹ F (w, x₀ + s (x - x₀)) ds` is analytic there;
* `analyticOnNhd_primitive`: the primitive `(w, x) ↦ ∫_c^x F (w, t) dt` is analytic on `S × ℝ` if
  `F` is (for fixed `w₀ ∈ S`, the set of `x` where it is analytic at `(w₀, x)` is open, closed by
  the local statement, and contains `c`);
* `analyticOnNhd_integral_param`: `z ↦ ∫_{a z}^{b z} F (z, t) dt` is analytic on `S` for
  analytic limits `a`, `b`.

This is the analytic counterpart of `ObtuseFive.contDiffOn_integral_param`, and it is what
Section 16.4.3 uses ("The implicit function theorem gives real analyticity on each open branch")
for the analytic dependence clause of Theorem 13.6.3.
-/

noncomputable section

namespace AngledSofa.Paper.ParamAnalytic

open Real Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The linear map `(h, x) ↦ (h, s x)`. -/
def scaleSnd (s : ℝ) : W × ℝ →L[ℝ] W × ℝ :=
  (ContinuousLinearMap.id ℝ W).prodMap (s • ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem scaleSnd_apply (s : ℝ) (v : W × ℝ) : scaleSnd s v = (v.1, s * v.2) := rfl

theorem norm_scaleSnd_apply_le {s : ℝ} (hs : |s| ≤ 1) (v : W × ℝ) : ‖scaleSnd s v‖ ≤ ‖v‖ := by
  rw [scaleSnd_apply, Prod.norm_def, Prod.norm_def]
  refine max_le_max le_rfl ?_
  rw [norm_mul]
  calc ‖s‖ * ‖v.2‖ ≤ 1 * ‖v.2‖ := by gcongr; simpa using hs
    _ = ‖v.2‖ := one_mul _

theorem continuous_scaleSnd : Continuous (scaleSnd (W := W)) := by
  unfold scaleSnd
  have : Continuous fun s : ℝ => s • ContinuousLinearMap.id ℝ ℝ := continuous_id.smul continuous_const
  exact (ContinuousLinearMap.prodMapL ℝ W W ℝ ℝ).continuous.comp
    (continuous_const.prodMk this)

/-- The series of `v ↦ ∫₀¹ G (v.1, s v.2) ds`. -/
def scaleSeries (p : FormalMultilinearSeries ℝ (W × ℝ) ℝ) : FormalMultilinearSeries ℝ (W × ℝ) ℝ :=
  fun n => ∫ s in (0 : ℝ)..1, (p n).compContinuousLinearMap (fun _ => scaleSnd s)

theorem continuous_scaleTerm (p : FormalMultilinearSeries ℝ (W × ℝ) ℝ) (n : ℕ) :
    Continuous fun s : ℝ => (p n).compContinuousLinearMap (fun _ : Fin n => scaleSnd (W := W) s) := by
  have h := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => W × ℝ) (fun _ : Fin n => W × ℝ) ℝ).cont
  have h2 : Continuous fun s : ℝ => (fun _ : Fin n => scaleSnd (W := W) s) :=
    continuous_pi fun _ => continuous_scaleSnd
  exact (ContinuousLinearMap.apply ℝ _ (p n)).continuous.comp (h.comp h2)

theorem norm_scaleSeries_le (p : FormalMultilinearSeries ℝ (W × ℝ) ℝ) (n : ℕ) :
    ‖scaleSeries p n‖ ≤ ‖p n‖ := by
  unfold scaleSeries
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖p n‖) (f := fun s : ℝ => (p n).compContinuousLinearMap (fun _ : Fin n => scaleSnd (W := W) s))
    (fun s hs => by
      refine ((p n).norm_compContinuousLinearMap_le _).trans ?_
      have hs' : |s| ≤ 1 := by
        rw [uIoc_of_le zero_le_one] at hs
        rw [abs_of_pos hs.1]; exact hs.2
      calc ‖p n‖ * ∏ i : Fin n, ‖scaleSnd (W := W) s‖ ≤ ‖p n‖ * ∏ i : Fin n, (1 : ℝ) := by
            gcongr with i
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              rw [one_mul]; exact norm_scaleSnd_apply_le hs' v
        _ = ‖p n‖ := by simp)
  simpa using this

theorem radius_le_scaleSeries (p : FormalMultilinearSeries ℝ (W × ℝ) ℝ) :
    p.radius ≤ (scaleSeries p).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  exact (scaleSeries p).le_radius_of_bound C fun n =>
    (mul_le_mul_of_nonneg_right (norm_scaleSeries_le p n) (by positivity)).trans (hC n)

theorem scaleSeries_apply (p : FormalMultilinearSeries ℝ (W × ℝ) ℝ) (n : ℕ) (y : W × ℝ) :
    scaleSeries p n (fun _ => y) = ∫ s in (0 : ℝ)..1, p n (fun _ => scaleSnd s y) := by
  unfold scaleSeries
  have hi : IntervalIntegrable (fun s : ℝ =>
      (p n).compContinuousLinearMap (fun _ : Fin n => scaleSnd (W := W) s)) volume 0 1 :=
    (continuous_scaleTerm p n).intervalIntegrable 0 1
  have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => W × ℝ) ℝ (fun _ => y)).intervalIntegral_comp_comm hi
  rw [← ContinuousMultilinearMap.apply_apply (𝕜 := ℝ), ← this]
  rfl

theorem hasFPowerSeriesOnBall_scale {G : W × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (W × ℝ) ℝ}
    {r : ℝ≥0∞} (hG : HasFPowerSeriesOnBall G p 0 r) :
    HasFPowerSeriesOnBall (fun v : W × ℝ => ∫ s in (0 : ℝ)..1, G (v.1, s * v.2))
      (scaleSeries p) 0 r where
  r_le := hG.r_le.trans (radius_le_scaleSeries p)
  r_pos := hG.r_pos
  hasSum := by
    intro y hy
    simp_rw [scaleSeries_apply, zero_add]
    have hy0 : ‖y‖ₑ < r := by simpa using hy
    have hy' : (‖y‖₊ : ℝ≥0∞) < p.radius := lt_of_lt_of_le (by rwa [← enorm_eq_nnnorm]) hG.r_le
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖p n‖ * ‖y‖ ^ n) (fun n => ?_) (fun n => ?_) ?_ intervalIntegrable_const ?_
    · exact (((p n).cont.comp (continuous_pi fun _ =>
        (continuous_scaleSnd.clm_apply continuous_const)))).aestronglyMeasurable
    · refine Eventually.of_forall fun s hs => ?_
      have hs' : |s| ≤ 1 := by
        rw [uIoc_of_le zero_le_one] at hs
        rw [abs_of_pos hs.1]; exact hs.2
      refine (p n).le_opNorm_mul_pow_of_le ?_
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_scaleSnd_apply_le hs' y
    · exact Eventually.of_forall fun s _ => by
        simpa using p.summable_norm_mul_pow hy'
    · refine Eventually.of_forall fun s hs => ?_
      have hs' : |s| ≤ 1 := by
        rw [uIoc_of_le zero_le_one] at hs
        rw [abs_of_pos hs.1]; exact hs.2
      have hm : scaleSnd s y ∈ Metric.eball (0 : W × ℝ) r := by
        rw [Metric.mem_eball, edist_zero_right] at hy ⊢
        refine lt_of_le_of_lt ?_ hy
        rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
          coe_nnnorm]
        exact norm_scaleSnd_apply_le hs' y
      simpa using hG.hasSum hm

/-- `v ↦ ∫₀¹ G (v.1, s v.2) ds` is analytic at `0` if `G` is. -/
theorem analyticAt_integral_scale {G : W × ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    AnalyticAt ℝ (fun v : W × ℝ => ∫ s in (0 : ℝ)..1, G (v.1, s * v.2)) 0 := by
  obtain ⟨p, r, hp⟩ := hG
  exact ⟨_, _, hasFPowerSeriesOnBall_scale hp⟩

/-- **Local primitive**: if `F` is analytic at `(w₀, x₀)`, then `(w, x) ↦ ∫_{x₀}^x F (w, t) dt`
is analytic at `(w₀, x₀)`. -/
theorem analyticAt_primitive_local {F : W × ℝ → ℝ} {w₀ : W} {x₀ : ℝ}
    (hF : AnalyticAt ℝ F (w₀, x₀)) :
    AnalyticAt ℝ (fun v : W × ℝ => ∫ t in x₀..v.2, F (v.1, t)) (w₀, x₀) := by
  set G : W × ℝ → ℝ := fun v => F ((w₀, x₀) + v) with hGdef
  have hG : AnalyticAt ℝ G 0 := by
    have h1 : AnalyticAt ℝ (fun v : W × ℝ => (w₀, x₀) + v) 0 :=
      analyticAt_const.add analyticAt_id
    exact AnalyticAt.comp (g := F) (by simpa using hF) h1
  have hK := analyticAt_integral_scale hG
  have hK' : AnalyticAt ℝ (fun v : W × ℝ =>
      ∫ s in (0 : ℝ)..1, G ((v - (w₀, x₀)).1, s * (v - (w₀, x₀)).2)) (w₀, x₀) := by
    have h1 : AnalyticAt ℝ (fun v : W × ℝ => v - (w₀, x₀)) (w₀, x₀) :=
      analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (g := fun v : W × ℝ => ∫ s in (0 : ℝ)..1, G (v.1, s * v.2))
      (by simpa using hK) h1
  have hx : AnalyticAt ℝ (fun v : W × ℝ => v.2 - x₀) (w₀, x₀) :=
    analyticAt_snd.sub analyticAt_const
  refine (hx.smul hK').congr (Eventually.of_forall fun v => ?_)
  simp only [hGdef, Prod.fst_sub, Prod.snd_sub, Prod.mk_add_mk, add_sub_cancel]
  have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun t => F (v.1, t)) (v.2 - x₀) x₀
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
  show (v.2 - x₀) * (∫ s in (0 : ℝ)..1, F (v.1, x₀ + s * (v.2 - x₀))) = _
  rw [← this, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [mul_comm]

/-- **Primitive**: if `F` is analytic on `S × ℝ`, then `(w, x) ↦ ∫_c^x F (w, t) dt` is analytic
on `S × ℝ`. -/
theorem analyticOnNhd_primitive {S : Set W} (hSo : IsOpen S) {F : W × ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F (S ×ˢ univ)) (c : ℝ) :
    AnalyticOnNhd ℝ (fun v : W × ℝ => ∫ t in c..v.2, F (v.1, t)) (S ×ˢ univ) := by
  set Φ : W × ℝ → ℝ := fun v => ∫ t in c..v.2, F (v.1, t) with hΦ
  rintro ⟨w₀, x₀⟩ ⟨hw₀, -⟩
  have hcont : ∀ w ∈ S, Continuous fun t : ℝ => F (w, t) := fun w hw =>
    continuous_iff_continuousAt.mpr fun t =>
      ((hF (w, t) ⟨hw, trivial⟩).continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
  have hline : Continuous fun x : ℝ => ((w₀, x) : W × ℝ) := continuous_const.prodMk continuous_id
  set T : Set ℝ := {x | AnalyticAt ℝ Φ (w₀, x)} with hT
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (hline.tendsto x).eventually hx.eventually_analyticAt
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hΨ := analyticAt_primitive_local (hF (w₀, x) ⟨hw₀, trivial⟩)
    have hev := (hline.tendsto x).eventually hΨ.eventually_analyticAt
    obtain ⟨y, hyT, hyΨ⟩ := (mem_closure_iff_frequently.mp hx).and_eventually hev |>.exists
    have h1 : AnalyticAt ℝ (fun v : W × ℝ => Φ (v.1, y)) (w₀, x) :=
      AnalyticAt.comp (g := Φ) (f := fun v : W × ℝ => (v.1, y)) (x := (w₀, x)) hyT (analyticAt_fst.prod analyticAt_const)
    have h2 : AnalyticAt ℝ (fun v : W × ℝ => ∫ t in x..y, F (v.1, t)) (w₀, x) :=
      AnalyticAt.comp (g := fun v : W × ℝ => ∫ t in x..v.2, F (v.1, t))
        (f := fun v : W × ℝ => (v.1, y)) (x := (w₀, x)) hyΨ
        (analyticAt_fst.prod analyticAt_const)
    have hS : ∀ᶠ v : W × ℝ in 𝓝 (w₀, x), v.1 ∈ S := by
      exact continuousAt_fst.preimage_mem_nhds (hSo.mem_nhds hw₀)
    refine ((h1.add hΨ).sub h2).congr ?_
    filter_upwards [hS] with v hv
    have hi := hcont v.1 hv
    simp only [hΦ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable c y)
      (hi.intervalIntegrable y v.2), ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable y x) (hi.intervalIntegrable x v.2)]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [intervalIntegral.integral_symm x y]
    ring
  have huniv : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨c, by
    simpa [hT, hΦ] using analyticAt_primitive_local (x₀ := c) (hF (w₀, c) ⟨hw₀, trivial⟩)⟩
  have : x₀ ∈ T := huniv ▸ trivial
  exact this

/-- **Analytic dependence of integrals on parameters.** If `F` is real analytic on `S × ℝ`
(`S` open) and the limits `a`, `b` are real analytic on `S`, then
`z ↦ ∫_{a z}^{b z} F (z, t) dt` is real analytic on `S`. -/
theorem analyticOnNhd_integral_param {S : Set W} (hS : IsOpen S) {F : W × ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F (S ×ˢ univ)) {a b : W → ℝ} (ha : AnalyticOnNhd ℝ a S)
    (hb : AnalyticOnNhd ℝ b S) :
    AnalyticOnNhd ℝ (fun z => ∫ t in a z..b z, F (z, t)) S := by
  have hΦ := analyticOnNhd_primitive hS hF 0
  intro z hz
  have hcomp : ∀ {u : W → ℝ}, AnalyticOnNhd ℝ u S →
      AnalyticAt ℝ (fun z => ∫ t in (0 : ℝ)..u z, F (z, t)) z := fun {u} hu =>
    AnalyticAt.comp (g := fun v : W × ℝ => ∫ t in (0 : ℝ)..v.2, F (v.1, t))
      (f := fun z => (z, u z)) (x := z) (hΦ (z, u z) ⟨hz, trivial⟩)
      (analyticAt_id.prod (hu z hz))
  refine ((hcomp hb).sub (hcomp ha)).congr ?_
  filter_upwards [hS.mem_nhds hz] with z' hz'
  have hi : Continuous fun t : ℝ => F (z', t) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hF (z', t) ⟨hz', trivial⟩).continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
  exact intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)

end AngledSofa.Paper.ParamAnalytic
