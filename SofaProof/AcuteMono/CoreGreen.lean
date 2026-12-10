import SofaProof.AcuteMono.PieceCtx

/-!
# Green's formula for the core term (`CoreGreen`)

The core term is `∫_φ^{θ-φ} (G cos (θ - t) + F cos t) q₂ dt = -∫_φ^{θ-φ} q₂ ∂_t q₁ dt`
(equation (10.1)). `hasDerivAt_greenPiece` applies with `X = q₂`, `W = -∂_t q₁`, written through
the integrand of the outer corner (`coreW`, `core_W_eq`), and `ẏ = -∂_θ q₁`. Since
`∂_θ q = Ẏ - τ' (cos t, sin t)` and `τ' sin θ = τ`, the bulk term is
`∫ (G Ẏ·u_α + F Ẏ·u_β - τ G)`, and the end terms are `-[q₂ · d/dθ q₁(θ, e(θ))]_φ^{θ-φ}`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open scoped NNReal Interval

/-- `-∂_t q₁`, written through the integrand of `y₁`. -/
def coreW (θ t : ℝ) : ℝ := hY1 θ t * (sin θ)⁻¹ - tan (θ / 2) * sin t - cos t

theorem core_W_eq {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    Ga θ (arm5 θ) t * cos (θ - t) + Fa θ (arm5 θ) t * cos t = coreW θ t := by
  have h := tau_one_add hs
  simp only [Ga, Fa, coreW, hY1]
  rw [cos_sub]
  field_simp
  linear_combination (-cos t) * h

section

variable (pa : AcuteParameters)
include pa

theorem continuousAt_hY1_joint {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => hY1 z.1 z.2) (θ₀, t₀) := by
  have hA := continuousAt_arm5 pa (x₁ := t₀) h₀ h₁
  have hR : ContinuousAt (fun z : ℝ × ℝ => arm5 z.1 (z.1 - z.2)) (θ₀, t₀) := by
    have := continuousAt_arm5 pa (x₁ := θ₀ - t₀) h₀ h₁
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ => arm5 q.1 q.2)
      (f := fun z : ℝ × ℝ => (z.1, z.1 - z.2)) this (by fun_prop)
  unfold hY1
  exact (hR.mul (by fun_prop)).add (hA.mul (by fun_prop))

theorem continuousAt_hY2_joint {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => hY2 z.1 z.2) (θ₀, t₀) := by
  have hA := continuousAt_arm5 pa (x₁ := t₀) h₀ h₁
  have hR : ContinuousAt (fun z : ℝ × ℝ => arm5 z.1 (z.1 - z.2)) (θ₀, t₀) := by
    have := continuousAt_arm5 pa (x₁ := θ₀ - t₀) h₀ h₁
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ => arm5 q.1 q.2)
      (f := fun z : ℝ × ℝ => (z.1, z.1 - z.2)) this (by fun_prop)
  unfold hY2
  exact (hR.mul (by fun_prop)).sub (hA.mul (by fun_prop))

theorem continuousAt_tan_half_fst {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => tan (z.1 / 2)) (θ₀, t₀) := by
  have S := setup_of pa h₀ h₁
  have hc2 := (trig_ne S.h0 S.h1).2.2
  exact ContinuousAt.comp (g := tan) (f := fun z : ℝ × ℝ => z.1 / 2)
    (continuousAt_tan.2 hc2) (by fun_prop)

/-- **Green's formula for the core term.** -/
theorem coreGreen : CoreGreen := by
  intro θ₀ h₀ h₁ Y₁ Y₂ hY
  have S := setup_of pa h₀ h₁
  obtain ⟨hs0, hc0, hc20⟩ := trig_ne S.h0 S.h1
  have hf0 : Continuous (arm5 θ₀) := S.continuous_arm
  obtain ⟨ε, hε, hsU, hU1, hU2, hUt, hUi, -, -⟩ := family_ctx pa h₀ h₁
  obtain ⟨-, hUY2⟩ := ulip_Y pa hsU hU1 hU2 hUt hUi S.h0.le
  have hsn : Metric.ball θ₀ ε ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hε
  have hcd := differentiableAt_fivePhaseConstants pa h₀ h₁
  set a : ℝ → ℝ := fun θ => (fivePhaseConstants θ).1 with ha_def
  set b : ℝ → ℝ := fun θ => θ - (fivePhaseConstants θ).1 with hb_def
  have ha : HasDerivAt a (deriv a θ₀) θ₀ := (differentiableAt_fst.comp θ₀ hcd).hasDerivAt
  have hb : HasDerivAt b (1 - deriv a θ₀) θ₀ := (hasDerivAt_id θ₀).sub ha
  have hab : a θ₀ ≤ b θ₀ := S.φ_lt_θφ.le
  have haK : Icc (a θ₀) (b θ₀) ⊆ Icc 0 θ₀ := Icc_subset_Icc S.φpos.le (by
    simp only [hb_def]; linarith [S.φpos])
  have hK : Icc (a θ₀) (b θ₀) ⊆ KK θ₀ :=
    haK.trans (Icc_subset_Icc (by norm_num) (by linarith))
  set τ' := 1 / cos (θ₀ / 2) ^ 2 / 2 with hτ'
  have htan : HasDerivAt (fun θ => tan (θ / 2)) τ' θ₀ := by
    have := (hasDerivAt_tan hc20).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.congr_deriv (by simp [hτ']; ring)
  have hinv : HasDerivAt (fun θ => (sin θ)⁻¹) (-cos θ₀ / sin θ₀ ^ 2) θ₀ :=
    (hasDerivAt_sin θ₀).inv hs0
  -- the families
  set X : ℝ → ℝ → ℝ := fun θ t => Q2 θ (arm5 θ) t with hX_def
  have hUX : ULip (Metric.ball θ₀ ε) (KK θ₀) X :=
    (hUY2.sub ((ULip.ofX (k := cos) (M := 1) fun x _ => abs_cos_le_one x).add
      (hUt.mul (ULip.ofX (k := sin) (M := 1) fun x _ => abs_sin_le_one x)))).congr
      fun _ _ _ _ => rfl
  have hUW : ULip (Metric.ball θ₀ ε) (KK θ₀) coreW :=
    (((hU1.mul hUi).sub (hUt.mul (ULip.ofX (k := sin) (M := 1) fun x _ =>
      abs_sin_le_one x))).sub (ULip.ofX (k := cos) (M := 1) fun x _ =>
        abs_cos_le_one x)).congr fun _ _ _ _ => rfl
  have hUXW := (hUX.mul hUW).mono subset_rfl hK
  have hcont : ∀ θ ∈ Ioo φStar (π / 2), Continuous (X θ) ∧ Continuous (coreW θ) := by
    intro θ hθ
    have hf := continuous_arm5 pa hθ.1 hθ.2
    have h1 := (continuous_hY pa hθ).1
    exact ⟨continuous_Q2 hf, by unfold coreW; fun_prop⟩
  -- the derivatives at fixed time
  set Xd : ℝ → ℝ := fun t => Y₂ t - τ' * sin t with hXd_def
  set Wd : ℝ → ℝ := fun t =>
    hY1d θ₀ t * (sin θ₀)⁻¹ + hY1 θ₀ t * (-cos θ₀ / sin θ₀ ^ 2) - τ' * sin t with hWd_def
  have hXd : ∀ t ∈ Icc 0 θ₀, HasDerivAt (fun θ => X θ t) (Xd t) θ₀ := fun t ht => by
    have := (hasDerivAt_along_const (hY.2.2.2 t ht)).sub
      ((hasDerivAt_const θ₀ (cos t)).add (htan.mul_const (sin t)))
    exact this.congr_deriv (by simp [hXd_def])
  have hWd : ∀ t, t ∉ brk θ₀ → HasDerivAt (fun θ => coreW θ t) (Wd t) θ₀ := fun t ht => by
    have := (((hasDerivAt_hY1 pa h₀ h₁ ht).mul hinv).sub (htan.mul_const (sin t))).sub
      (hasDerivAt_const θ₀ (cos t))
    exact this.congr_deriv (by simp only [hWd_def]; ring)
  obtain ⟨hF'i, hfix⟩ := hasDerivAt_integral_ULip hab hsn hUXW
    (fun θ hθ => ((hcont θ (hsU hθ)).1.mul (hcont θ (hsU hθ)).2).continuousOn)
    (brk_countable θ₀) (fun t ht htS => (hXd t (haK ht)).mul (hWd t htS))
  -- the primitive of `Wd`
  set Yd : ℝ → ℝ := fun t => -(Y₁ t - τ' * cos t) with hYd_def
  have hmin : min (a θ₀) (b θ₀) = a θ₀ := min_eq_left hab
  have hmax : max (a θ₀) (b θ₀) = b θ₀ := max_eq_right hab
  have hYt : ∀ t ∈ Ioo (min (a θ₀) (b θ₀)) (max (a θ₀) (b θ₀)) \ brk θ₀,
      HasDerivAt Yd (Wd t) t := by
    rintro t ⟨ht, htS⟩
    rw [hmin, hmax] at ht
    have htI : t ∈ Ioo 0 θ₀ := ⟨by linarith [ht.1, S.φpos], by
      have := ht.2; simp only [hb_def] at this; linarith [S.φpos]⟩
    have hev : Y₁ =ᶠ[𝓝 t] Ydot1 θ₀ := by
      filter_upwards [Ioo_mem_nhds htI.1 htI.2] with x hx
      exact (ydot_eq pa h₀ h₁ hY (Ioo_subset_Icc_self hx)).1
    have hD := (hasDerivAt_Ydot1 pa h₀ h₁ ⟨by linarith [htI.1], by linarith [htI.2]⟩
      htS).congr_of_eventuallyEq hev
    have := (hD.sub ((hasDerivAt_cos t).const_mul τ')).neg
    exact this.congr_deriv (by simp only [hWd_def]; ring)
  -- joint continuity at the ends
  have hjoint : ∀ t₀ ∈ Icc 0 θ₀,
      ContinuousAt (fun z : ℝ × ℝ => X z.1 z.2 * coreW z.1 z.2) (θ₀, t₀) := by
    intro t₀ ht₀
    have hY2c := (hY.2.2.2 t₀ ht₀).continuousAt
    have ht := continuousAt_tan_half_fst pa h₀ h₁ t₀
    have h1 := continuousAt_hY1_joint pa h₀ h₁ t₀
    have hi : ContinuousAt (fun z : ℝ × ℝ => (sin z.1)⁻¹) (θ₀, t₀) :=
      ((continuous_sin.comp continuous_fst).continuousAt).inv₀ hs0
    have hXc : ContinuousAt (fun z : ℝ × ℝ => X z.1 z.2) (θ₀, t₀) := by
      simp only [hX_def, Q2]
      exact hY2c.sub ((continuous_cos.comp continuous_snd).continuousAt.add
        (ht.mul (continuous_sin.comp continuous_snd).continuousAt))
    have hWc : ContinuousAt (fun z : ℝ × ℝ => coreW z.1 z.2) (θ₀, t₀) := by
      unfold coreW
      exact ((h1.mul hi).sub (ht.mul (continuous_sin.comp continuous_snd).continuousAt)).sub
        (continuous_cos.comp continuous_snd).continuousAt
    exact hXc.mul hWc
  have hi : ∀ᶠ θ in 𝓝 θ₀, ∀ u v,
      IntervalIntegrable (fun t => X θ t * coreW θ t) volume u v := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ u v
    exact ((hcont θ hθ).1.mul (hcont θ hθ).2).intervalIntegrable u v
  have hXt : ∀ t ∈ Ioo (min (a θ₀) (b θ₀)) (max (a θ₀) (b θ₀)) \ brk θ₀,
      HasDerivAt (X θ₀) (Ga θ₀ (arm5 θ₀) t * sin (θ₀ - t) - Fa θ₀ (arm5 θ₀) t * sin t) t :=
    fun t _ => hasDerivAt_Q2 hs0 hf0 t
  have hY1c : Continuous Y₁ := hY.1
  have hY2c : Continuous Y₂ := hY.2.1
  have hXdc : Continuous Xd := by simp only [hXd_def]; fun_prop
  have hYdc : Continuous Yd := by simp only [hYd_def]; fun_prop
  have hW0c : Continuous (coreW θ₀) := (hcont θ₀ ⟨h₀, h₁⟩).2
  have i1 : IntervalIntegrable (fun t => Xd t * coreW θ₀ t) volume (a θ₀) (b θ₀) :=
    (hXdc.mul hW0c).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => X θ₀ t * Wd t) volume (a θ₀) (b θ₀) := by
    have := hF'i.sub i1
    refine this.congr fun t _ => ?_
    ring
  have hGac : Continuous fun t => Ga θ₀ (arm5 θ₀) t := continuous_Ga hf0
  have hFac : Continuous fun t => Fa θ₀ (arm5 θ₀) t := continuous_Fa hf0
  have i3 : IntervalIntegrable (fun t => (Ga θ₀ (arm5 θ₀) t * sin (θ₀ - t) -
      Fa θ₀ (arm5 θ₀) t * sin t) * Yd t) volume (a θ₀) (b θ₀) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hG := hasDerivAt_greenPiece (X := X) (W := coreW) (Xd := Xd) (Wd := Wd) (Yd := Yd)
    ha hb (hjoint _ (haK ⟨le_rfl, hab⟩)) (hjoint _ (haK ⟨hab, le_rfl⟩)) hi hfix
    (brk_countable θ₀) (continuous_Q2 hf0).continuousOn hXt hYdc.continuousOn hYt i1 i2 i3
  -- the end terms
  have hend : ∀ (e : ℝ → ℝ) (e' : ℝ), HasDerivAt e e' θ₀ → e θ₀ ∈ Icc 0 θ₀ →
      deriv (fun θ => Q1 θ (arm5 θ) (e θ)) θ₀ = -(coreW θ₀ (e θ₀) * e' + Yd (e θ₀)) := by
    intro e e' he heI
    have hcurve : HasDerivAt (fun θ : ℝ => ((θ, e θ) : ℝ × ℝ)) ((1 : ℝ), e') θ₀ :=
      (hasDerivAt_id θ₀).prodMk he
    have hY1d := (hY.2.2.1 (e θ₀) heI).comp_hasDerivAt θ₀ hcurve
    have := hY1d.sub ((htan.mul he.cos).sub he.sin)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)).deriv.trans ?_
    · simp [Q1]
    · simp only [ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, coreW, hYd_def, Y1t, hY1]
      ring
  have hea := hend a (deriv a θ₀) ha (haK ⟨le_rfl, hab⟩)
  have heb := hend b (1 - deriv a θ₀) hb (haK ⟨hab, le_rfl⟩)
  have hτ := tau_deriv_mul_sin hc20
  refine (hG.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds h₀ h₁] with θ hθ
    have hs : sin θ ≠ 0 := (trig_ne ((φStar_pos pa).trans hθ.1) hθ.2).1
    unfold coreTerm
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hX_def]
    rw [core_W_eq hs, mul_comm]
  · have hbulk : ∫ t in a θ₀..b θ₀, (Xd t * coreW θ₀ t -
        (Ga θ₀ (arm5 θ₀) t * sin (θ₀ - t) - Fa θ₀ (arm5 θ₀) t * sin t) * Yd t) =
        ∫ t in (fivePhaseConstants θ₀).1..θ₀ - (fivePhaseConstants θ₀).1,
          (Ga θ₀ (arm5 θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (arm5 θ₀) t * dotB Y₁ Y₂ t -
            tan (θ₀ / 2) * Ga θ₀ (arm5 θ₀) t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hsum : sin t * cos (θ₀ - t) + sin (θ₀ - t) * cos t = sin θ₀ := by
        rw [mul_comm (sin (θ₀ - t)), ← sin_add]; ring_nf
      simp only [← core_W_eq hs0, hXd_def, hYd_def, dotA, dotB]
      linear_combination (-τ' * Ga θ₀ (arm5 θ₀) t) * hsum - Ga θ₀ (arm5 θ₀) t * hτ
    rw [hbulk, hea, heb]
    simp only [hX_def, ha_def, hb_def]
    ring

end

end AngledSofa.AcuteMono
