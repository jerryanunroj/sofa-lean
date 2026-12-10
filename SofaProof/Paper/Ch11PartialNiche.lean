import SofaProof.Acute.NicheArea
import SofaProof.Acute.MaxCap
import SofaProof.Paper.Ch11PartialArea

/-!
# The niche bound under (WI) for a partial turn (Lemma 8.2.1, `ω < θ`)

`SofaProof/Acute/NicheArea.lean` proves Lemma 8.2.1 for a full turn. Here
`0 < ω < θ < π/2`, `ε = θ − ω`. The inner corner `q = q_K` starts on the floor,
`q₂(0) = 0`, and ends on the line `ℓ : p · n_ε = 0`, so `q₂(ω) = −q₁(ω) tan ε`. Integration
by parts gives `J(q) = −∫_0^ω q₂ q₁' − ½ x₁² tan ε` with `x₁ = q₁(ω)`
(`curveJ_innerC_eq_neg_partial`). Under (WI), `q₁' ≤ 0`; at abscissa `x` the fan starts at
height `L(x) = max(0, −x tan ε)` (`fanFloor`), and every slice
`{q₁(t)} × [L(q₁(t)), q₂(t))`, `t ∈ (0, ω)`, lies in the niche
(`mem_nicheθ_below_partial`). Splitting `q₂ ≤ (q₂ − L(q₁))⁺ + L(q₁)`, Cavalieri's principle
and the substitution `x = q₁(t)` bound the first part by `|N(K)|` and the second by
`∫_{x₁}^{0} (−x tan ε) dx ≤ ½ x₁² tan ε`. This is **Lemma 8.2.1** for a partial turn
(`lemma821_partial`): `J(q_K) ≤ |N(K)|`, hence `A_ω(K) ≤ Q_ω(K)` (`areaθ_le_qone_partial`),
which is Theorem 11.4.1(b).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal Interval

variable {θ ω : ℝ} {K : Set ℝ²}

/-- The height `L(x) = max(0, −x tan ε)` at which the fan `Υ` starts above abscissa `x`. -/
def fanFloor (θ ω x : ℝ) : ℝ := max 0 (-(x * tan (θ - ω)))

section corner

variable (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K)
include hω0 hωθ hθ1 hK

theorem ac_innerC_coord_partial (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => innerC θ K t i) 0 ω := by
  obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  have ha := (hLa.lipschitzOnWith (s := uIcc 0 ω)).absolutelyContinuousOnInterval
  have hb := (hLb.lipschitzOnWith (s := uIcc 0 ω)).absolutelyContinuousOnInterval
  have h1 : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) 0 ω :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hct : AbsolutelyContinuousOnInterval (fun t => cos t) 0 ω :=
    contDiff_cos.contDiffOn.absolutelyContinuousOnInterval
  have hst : AbsolutelyContinuousOnInterval (fun t => sin t) 0 ω :=
    contDiff_sin.contDiffOn.absolutelyContinuousOnInterval
  have hcθt : AbsolutelyContinuousOnInterval (fun t => cos (θ - t)) 0 ω :=
    (show ContDiff ℝ 1 fun t => cos (θ - t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hsθt : AbsolutelyContinuousOnInterval (fun t => sin (θ - t)) 0 ω :=
    (show ContDiff ℝ 1 fun t => sin (θ - t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  fin_cases i
  · have := ((hct.fun_mul (ha.fun_sub h1)).fun_sub (hcθt.fun_mul (hb.fun_sub h1))).const_mul
      (sin θ)⁻¹
    convert this using 1
    funext t
    show innerC θ K t 0 = _
    rw [eq_inv_mul_iff_mul_eq₀ hs, mul_comm, innerC_zero_mul_sin hs hc]
  · have := ((hst.fun_mul (ha.fun_sub h1)).fun_add (hsθt.fun_mul (hb.fun_sub h1))).const_mul
      (sin θ)⁻¹
    convert this using 1
    funext t
    show innerC θ K t 1 = _
    rw [eq_inv_mul_iff_mul_eq₀ hs, mul_comm, innerC_one_mul_sin hs hc]

/-- The start of the inner corner lies on the floor: `q₂(0) = 0`. -/
theorem innerC_one_zero_partial : innerC θ K 0 1 = 0 := by
  obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  have h := innerC_one_mul_sin (K := K) hs hc 0
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [hb1, sin_zero, sub_zero, sub_self, mul_zero, zero_mul, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_right hs

/-- The end of the inner corner lies on `ℓ`: `q₁(ω) sin ε + q₂(ω) cos ε = 0`. -/
theorem innerC_end_partial :
    innerC θ K ω 0 * sin (θ - ω) + innerC θ K ω 1 * cos (θ - ω) = 0 := by
  obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  have h := inner_innerC_u_al hs hc K ω
  rw [hK.supp_end, sub_self, inner_u_al] at h
  exact h

/-- `J(q_K) = −∫_0^ω q₂ q₁' + ½ q₁(ω) q₂(ω)` (integration by parts, `q₂(0) = 0`). -/
theorem curveJ_innerC_eq_neg_partial :
    curveJ (innerC θ K) 0 ω =
      -(∫ t in (0 : ℝ)..ω, innerC θ K t 1 * deriv (fun s => innerC θ K s 0) t) +
        (1 / 2) * (innerC θ K ω 0 * innerC θ K ω 1) := by
  obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  set q1 : ℝ → ℝ := fun s => innerC θ K s 0 with hq1
  set q2 : ℝ → ℝ := fun s => innerC θ K s 1 with hq2
  have h1 : AbsolutelyContinuousOnInterval q1 0 ω := ac_innerC_coord_partial hω0 hωθ hθ1 hK 0
  have h2 : AbsolutelyContinuousOnInterval q2 0 ω := ac_innerC_coord_partial hω0 hωθ hθ1 hK 1
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) ω →
      cross (innerC θ K t) (deriv (innerC θ K) t) = q1 t * deriv q2 t - q2 t * deriv q1 t := by
    filter_upwards [hLa.ae_differentiableAt, hLb.ae_differentiableAt] with t hta htb _
    have hD := hasDerivAt_innerC hs hc hta htb
    set D := (deriv (suppA θ K) t - Fn.kapA θ (suppA θ K t) (suppB K t)) • u (al θ t) +
        (suppA θ K t - 1 + (deriv (suppB K) t - cos θ * deriv (suppA θ K) t) / sin θ) •
          v (al θ t)
    have hd1 : HasDerivAt q1 (D 0) t := by
      have := hD.inner (𝕜 := ℝ) (hasDerivAt_const t (u 0))
      simp only [inner_zero_right, zero_add, inner_u_zero] at this
      exact this
    have hd2 : HasDerivAt q2 (D 1) t := by
      have := hD.inner (𝕜 := ℝ) (hasDerivAt_const t (u (π / 2)))
      simp only [inner_zero_right, zero_add, inner_u_pi_div_two] at this
      exact this
    rw [hD.deriv, hd1.deriv, hd2.deriv]
    rfl
  have hI1 : IntervalIntegrable (fun t => q1 t * deriv q2 t) volume 0 ω :=
    h2.intervalIntegrable_deriv.continuousOn_mul h1.continuousOn
  have hI2 : IntervalIntegrable (fun t => q2 t * deriv q1 t) volume 0 ω :=
    h1.intervalIntegrable_deriv.continuousOn_mul h2.continuousOn
  have hibp := h1.integral_mul_deriv_eq_deriv_mul h2
  have e0 : q2 0 = 0 := innerC_one_zero_partial hω0 hωθ hθ1 hK
  rw [e0, mul_zero, sub_zero] at hibp
  unfold curveJ
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub hI1 hI2, hibp]
  have : ∫ t in (0 : ℝ)..ω, deriv q1 t * q2 t = ∫ t in (0 : ℝ)..ω, q2 t * deriv q1 t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [this]
  ring

end corner

/-! ## Lemma 8.2.1 for a partial turn -/

/-- Under (WI) the slope of `q₁` is nonpositive on `(0, ω)`. -/
theorem deriv_innerC_zero_nonpos_partial (hWI : WIθ θ ω K) {t : ℝ} (ht : t ∈ Ioo 0 ω) :
    deriv (fun s => innerC θ K s 0) t ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ (fun s => innerC θ K s 0) t
  · have hacc : AccPt t (𝓟 (Icc 0 ω)) := by
      rw [accPt_principal_iff_nhdsWithin]
      have h1 : 𝓝[Ioo t ω] t ≤ 𝓝[Icc 0 ω \ {t}] t :=
        nhdsWithin_mono t fun x hx => ⟨⟨ht.1.le.trans hx.1.le, hx.2.le⟩, ne_of_gt hx.1⟩
      rw [nhdsWithin_Ioo_eq_nhdsGT ht.2] at h1
      exact Filter.NeBot.mono inferInstance h1
    exact hd.hasDerivAt.hasDerivWithinAt.nonpos_of_antitoneOn hacc hWI
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- `q₁` is injective where its slope does not vanish (it is antitone). -/
theorem injOn_innerC_zero_partial (hWI : WIθ θ ω K) :
    InjOn (fun s => innerC θ K s 0)
      (Ioo 0 ω ∩ deriv (fun s => innerC θ K s 0) ⁻¹' {0}ᶜ) := by
  set q1 : ℝ → ℝ := fun s => innerC θ K s 0
  have key : ∀ t1 ∈ Ioo 0 ω ∩ deriv q1 ⁻¹' {0}ᶜ, ∀ t2 ∈ Icc 0 ω, t1 < t2 → q1 t1 = q1 t2 →
      False := by
    intro t1 ht1 t2 ht2 hlt heq
    have ht1' : t1 ∈ Icc 0 ω := Ioo_subset_Icc_self ht1.1
    have hconst : ∀ x ∈ Icc t1 t2, q1 x = q1 t1 := by
      intro x hx
      have hx' : x ∈ Icc 0 ω := ⟨ht1'.1.trans hx.1, hx.2.trans ht2.2⟩
      have a1 : q1 x ≤ q1 t1 := hWI ht1' hx' hx.1
      have a2 : q1 t2 ≤ q1 x := hWI hx' ht2 hx.2
      linarith
    have hd0 : HasDerivWithinAt q1 0 (Icc t1 t2) t1 :=
      (hasDerivWithinAt_const t1 (Icc t1 t2) (q1 t1)).congr (fun x hx => hconst x hx) rfl
    have hd : HasDerivWithinAt q1 (deriv q1 t1) (Icc t1 t2) t1 :=
      (differentiableAt_of_deriv_ne_zero ht1.2).hasDerivAt.hasDerivWithinAt
    have := (uniqueDiffOn_Icc hlt t1 (left_mem_Icc.2 hlt.le)).eq_deriv _ hd hd0
    exact ht1.2 this
  intro t1 ht1 t2 ht2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key t1 ht1 t2 (Ioo_subset_Icc_self ht2.1) h heq
  · exact key t2 ht2 t1 (Ioo_subset_Icc_self ht1.1) h heq.symm

/-- The vertical segment from the fan floor up to the inner corner lies in the niche. -/
theorem mem_nicheθ_below_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) {t y : ℝ}
    (ht : t ∈ Ioo 0 ω) (hy0 : fanFloor θ ω (innerC θ K t 0) ≤ y) (hy : y < innerC θ K t 1) :
    !₂[innerC θ K t 0, y] ∈ nicheθ θ ω K := by
  have hpi := pi_pos
  obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩; linarith
  have hcθt : 0 < cos (θ - t) := cos_pos_of_mem_Ioo ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcε : 0 < cos (θ - ω) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e0 : (!₂[innerC θ K t 0, y] : ℝ²) 0 = innerC θ K t 0 := by simp
  have e1 : (!₂[innerC θ K t 0, y] : ℝ²) 1 = y := by simp
  have hy1 : 0 ≤ y := (le_max_left _ _).trans hy0
  have hy2 : -(innerC θ K t 0 * tan (θ - ω)) ≤ y := (le_max_right _ _).trans hy0
  refine ⟨⟨by rw [e1]; exact hy1, ?_⟩, mem_iUnion₂.2 ⟨t, ht, ?_, ?_⟩⟩
  · rw [inner_u_al, e0, e1]
    rw [tan_eq_sin_div_cos] at hy2
    have : -(innerC θ K t 0 * sin (θ - ω)) ≤ y * cos (θ - ω) := by
      have := mul_le_mul_of_nonneg_right hy2 hcε.le
      rwa [neg_mul, mul_assoc, div_mul_cancel₀ _ hcε.ne'] at this
    linarith
  · simp only [hpLt, mem_ofPred_eq]
    have h := inner_innerC_u_al hs hc K t
    rw [inner_u_al] at h ⊢
    rw [e0, e1, ← h]
    nlinarith [mul_lt_mul_of_pos_right hy hcθt]
  · simp only [hpLt, mem_ofPred_eq]
    have h := inner_innerC_u_be hs hc K t
    rw [inner_u_be] at h ⊢
    rw [e0, e1, ← h]
    nlinarith [mul_lt_mul_of_pos_right hy hct]

/-- `∫⁻_{[x₁, x₀]} L ≤ ½ x₁² tan ε`. -/
theorem lintegral_fanFloor_le (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (x₁ x₀ : ℝ) :
    ∫⁻ x in Icc x₁ x₀, ENNReal.ofReal (fanFloor θ ω x) ≤
      ENNReal.ofReal (1 / 2 * x₁ ^ 2 * tan (θ - ω)) := by
  have hT : 0 ≤ tan (θ - ω) := (tan_pos_of_pos_of_lt_pi_div_two (by linarith)
    (by linarith)).le
  set g : ℝ → ℝ≥0∞ := (Icc x₁ 0).indicator fun x => ENNReal.ofReal (-(x * tan (θ - ω)))
  have h1 : ∫⁻ x in Icc x₁ x₀, ENNReal.ofReal (fanFloor θ ω x) ≤ ∫⁻ x in Icc x₁ x₀, g x := by
    refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
    rcases le_or_gt 0 x with h | h
    · have : fanFloor θ ω x = 0 := max_eq_left (by nlinarith)
      rw [this, ENNReal.ofReal_zero]; exact bot_le
    · have hx' : x ∈ Icc x₁ 0 := ⟨hx.1, h.le⟩
      simp only [g, indicator_of_mem hx']
      exact ENNReal.ofReal_le_ofReal (max_le (by nlinarith) le_rfl)
  refine h1.trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_indicator measurableSet_Icc]
  rcases le_or_gt x₁ 0 with h | h
  · rw [← ofReal_integral_eq_lintegral_ofReal]
    · apply ENNReal.ofReal_le_ofReal
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
      have : ∫ x in x₁..0, -(x * tan (θ - ω)) = -((∫ x in x₁..0, x) * tan (θ - ω)) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
      rw [this, integral_id]
      nlinarith
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ fun x hx => by
        simp only [Pi.zero_apply]; nlinarith [hx.2]
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le

/-- **Lemma 8.2.1** for a partial turn (`0 < ω < θ < π/2`): every ω-cap satisfying (WI) has
`J(q_K) ≤ |N(K)|`. -/
theorem lemma821_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) (hK : IsCapθ θ ω K)
    (hWI : WIθ θ ω K) : curveJ (innerC θ K) 0 ω ≤ (volume (nicheθ θ ω K)).toReal := by
  have hsetup : Setup θ ω := ⟨hω0.trans hωθ, hθ1.le, hω0, hωθ.le⟩
  rw [curveJ_innerC_eq_neg_partial hω0 hωθ hθ1 hK]
  set q1 : ℝ → ℝ := fun s => innerC θ K s 0 with hq1
  set q2 : ℝ → ℝ := fun s => innerC θ K s 1 with hq2
  set N := nicheθ θ ω K
  set T := tan (θ - ω) with hTdef
  set L : ℝ → ℝ := fanFloor θ ω with hL
  set S := Ioo 0 ω ∩ deriv q1 ⁻¹' {0}ᶜ with hS
  have hT : 0 ≤ T := (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le
  have hSm : MeasurableSet S :=
    measurableSet_Ioo.inter ((measurable_deriv q1) (measurableSet_singleton 0).compl)
  have hSsub : S ⊆ Ioo 0 ω := inter_subset_left
  have hd : ∀ t ∈ S, HasDerivWithinAt q1 (deriv q1 t) S t := fun t ht =>
    (differentiableAt_of_deriv_ne_zero ht.2).hasDerivAt.hasDerivWithinAt
  have hLc : Continuous L := by rw [hL]; unfold fanFloor; fun_prop
  have hq2c : Continuous q2 := by
    -- `q₂` is a combination of Lipschitz supports
    obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
    have hc : 1 + cos θ ≠ 0 := by
      have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
    obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
    obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
    have hca := hLa.continuous
    have hcb := hLb.continuous
    have e : q2 = fun t => (sin t * (suppA θ K t - 1) + sin (θ - t) * (suppB K t - 1)) /
        sin θ := funext fun t => by
      rw [eq_div_iff hs]; exact innerC_one_mul_sin hs hc t
    rw [e]; fun_prop
  have hq1c : Continuous q1 := by
    obtain ⟨hs, -, -⟩ := FnP.trig_ne hω0 hωθ hθ1
    have hc : 1 + cos θ ≠ 0 := by
      have := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩; linarith
    obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
    obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
    have hca := hLa.continuous
    have hcb := hLb.continuous
    have e : q1 = fun t => (cos t * (suppA θ K t - 1) - cos (θ - t) * (suppB K t - 1)) /
        sin θ := funext fun t => by
      rw [eq_div_iff hs]; exact innerC_zero_mul_sin hs hc t
    rw [e]; fun_prop
  -- the part above the fan floor
  have hP : ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * (q2 t - L (q1 t))) ≤ volume N := by
    rw [volume_eq_lintegral_slices (measurableSet_nicheθ θ ω K)]
    calc ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * (q2 t - L (q1 t)))
        ≤ ∫⁻ t in S, ENNReal.ofReal |deriv q1 t| * volume {y : ℝ | !₂[q1 t, y] ∈ N} := by
          refine lintegral_mono_ae ((ae_restrict_iff' hSm).2 (ae_of_all _ fun t ht => ?_))
          rw [ENNReal.ofReal_mul (abs_nonneg _)]
          gcongr
          have hsub : Ico (L (q1 t)) (q2 t) ⊆ {y : ℝ | !₂[q1 t, y] ∈ N} := fun y hy =>
            mem_nicheθ_below_partial hω0 hωθ hθ1 (hSsub ht) hy.1 hy.2
          calc ENNReal.ofReal (q2 t - L (q1 t)) = volume (Ico (L (q1 t)) (q2 t)) := by
                rw [Real.volume_Ico]
            _ ≤ _ := measure_mono hsub
      _ = ∫⁻ x in q1 '' S, volume {y : ℝ | !₂[x, y] ∈ N} :=
          (lintegral_image_eq_lintegral_abs_deriv_mul hSm hd (injOn_innerC_zero_partial hWI)
            (fun x => volume {y : ℝ | !₂[x, y] ∈ N})).symm
      _ ≤ ∫⁻ x, volume {y : ℝ | !₂[x, y] ∈ N} := setLIntegral_le_lintegral _ _
  -- the part below the fan floor
  have hG : ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * L (q1 t)) ≤
      ENNReal.ofReal (1 / 2 * q1 ω ^ 2 * T) := by
    have himg : q1 '' S ⊆ Icc (q1 ω) (q1 0) := by
      rintro x ⟨t, ht, rfl⟩
      have ht' := Ioo_subset_Icc_self (hSsub ht)
      exact ⟨hWI ht' ⟨hω0.le, le_rfl⟩ ht'.2, hWI ⟨le_rfl, hω0.le⟩ ht' ht'.1⟩
    calc ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * L (q1 t))
        = ∫⁻ t in S, ENNReal.ofReal |deriv q1 t| * ENNReal.ofReal (L (q1 t)) := by
          refine lintegral_congr fun t => ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _)]
      _ = ∫⁻ x in q1 '' S, ENNReal.ofReal (L x) :=
          (lintegral_image_eq_lintegral_abs_deriv_mul hSm hd (injOn_innerC_zero_partial hWI)
            (fun x => ENNReal.ofReal (L x))).symm
      _ ≤ ∫⁻ x in Icc (q1 ω) (q1 0), ENNReal.ofReal (L x) := lintegral_mono_set himg
      _ ≤ _ := lintegral_fanFloor_le hω0 hωθ hθ1 _ _
  -- the integral as a set integral over `S`
  have hneg : ∀ t ∈ Ioo 0 ω, deriv q1 t ≤ 0 := fun t ht =>
    deriv_innerC_zero_nonpos_partial hWI ht
  have hI : IntervalIntegrable (fun t => q2 t * deriv q1 t) volume 0 ω :=
    (ac_innerC_coord_partial hω0 hωθ hθ1 hK 0).intervalIntegrable_deriv.continuousOn_mul
      (ac_innerC_coord_partial hω0 hωθ hθ1 hK 1).continuousOn
  have hIo : IntegrableOn (fun t => q2 t * deriv q1 t) (Ioo 0 ω) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hω0.le).1 hI).mono_set Ioo_subset_Ioc_self
  set F : ℝ → ℝ := fun t => |deriv q1 t| * q2 t
  have hF : IntegrableOn F (Ioo 0 ω) :=
    (hIo.neg).congr_fun (fun t ht => by
      simp only [F, Pi.neg_apply]; rw [abs_of_nonpos (hneg t ht)]; ring) measurableSet_Ioo
  have e1 : -∫ t in (0 : ℝ)..ω, q2 t * deriv q1 t = ∫ t in S, F t := by
    rw [intervalIntegral.integral_of_le hω0.le, integral_Ioc_eq_integral_Ioo, ← integral_neg,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hSsub]
    · refine setIntegral_congr_fun hSm fun t ht => ?_
      simp only [F]; rw [abs_of_nonpos (hneg t (hSsub ht))]; ring
    · intro t ht
      have : deriv q1 t = 0 := by
        by_contra h
        exact ht.2 ⟨ht.1, h⟩
      simp [this]
  rw [e1]
  have hFS : IntegrableOn F S := hF.mono_set hSsub
  have hfin : volume N ≠ ⊤ := hK.volume_nicheθ_ne_top hsetup
  have hmP : Measurable fun t => ENNReal.ofReal (|deriv q1 t| * (q2 t - L (q1 t))) :=
    ENNReal.measurable_ofReal.comp ((measurable_deriv q1).abs.mul
      (hq2c.measurable.sub (hLc.comp hq1c).measurable))
  have hsplit : ∫⁻ t in S, ENNReal.ofReal (F t) ≤
      volume N + ENNReal.ofReal (1 / 2 * q1 ω ^ 2 * T) := by
    calc ∫⁻ t in S, ENNReal.ofReal (F t)
        ≤ ∫⁻ t in S, (ENNReal.ofReal (|deriv q1 t| * (q2 t - L (q1 t))) +
            ENNReal.ofReal (|deriv q1 t| * L (q1 t))) := by
          refine lintegral_mono fun t => ?_
          refine le_trans (le_of_eq ?_) (ENNReal.ofReal_add_le)
          congr 1; simp only [F]; ring
      _ = (∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * (q2 t - L (q1 t)))) +
            ∫⁻ t in S, ENNReal.ofReal (|deriv q1 t| * L (q1 t)) := lintegral_add_left hmP _
      _ ≤ _ := add_le_add hP hG
  have hbound : ∫ t in S, F t ≤ (volume N).toReal + 1 / 2 * q1 ω ^ 2 * T := by
    calc ∫ t in S, F t ≤ ∫ t in S, max (F t) 0 :=
          setIntegral_mono hFS hFS.pos_part fun t => le_max_left _ _
      _ = (∫⁻ t in S, ENNReal.ofReal (F t)).toReal := by
          have hm : AEStronglyMeasurable (fun t => max (F t) 0) (volume.restrict S) :=
            hFS.pos_part.aestronglyMeasurable
          rw [integral_eq_lintegral_of_nonneg_ae (f := fun t => max (F t) 0)
            (ae_of_all _ fun t => le_max_right _ _) hm]
          congr 1
          refine lintegral_congr fun t => ?_
          simp
      _ ≤ (volume N + ENNReal.ofReal (1 / 2 * q1 ω ^ 2 * T)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hsplit
      _ = _ := by
          rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity)]
  -- the end point on `ℓ`
  have hend := innerC_end_partial hω0 hωθ hθ1 hK
  have hcε : 0 < cos (θ - ω) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hy1 : q2 ω = -(q1 ω * T) := by
    rw [hTdef, tan_eq_sin_div_cos]
    field_simp
    linarith
  show (∫ t in S, F t) + 1 / 2 * (q1 ω * q2 ω) ≤ _
  rw [hy1]
  nlinarith [hbound]

/-- **Theorem 8.1.2(b) for a partial turn**: every ω-cap, `0 < ω < θ < π/2`, satisfying (WI)
has `A_ω(K) ≤ Q_ω(K)`. This is Theorem 11.4.1(b). -/
theorem areaθ_le_qone_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2)
    (hK : IsCapθ θ ω K) (hWI : WIθ θ ω K) : areaθ θ ω K ≤ Qone θ ω K := by
  have := lemma821_partial hω0 hωθ hθ1 hK hWI
  unfold areaθ Qone
  linarith

end AngledSofa.Acute
