import SofaProof.ObtuseMono.AreaDeriv2Ctx
import SofaProof.ObtuseMono.AreaDerivPieces
import SofaProof.AcuteMono.PieceFive

/-!
# Green's formula for the half core (`ObtuseCoreGreen`)

The half-core integral is `C(θ) = ∫_{θ/2}^{θ-φ} -(q₂)' (m - q₁)` with `m = M / 2` and
`(q₂)' = G sin (θ - t) - F sin t` (`hasDerivAt_Q2`, Lemma 13.2.4(b)).  Since `(q₂)'` is the exact
time derivative of `q₂`, `C = m (q₂(θ/2) - q₂(θ - φ)) + ∫_{θ/2}^{θ-φ} q₁ (q₂)'`
(`coreO_eq`).  The product rule handles the first term (with `M' = midDotO`,
`hasDerivAt_MidO`), and Green's formula along the curve `q` (`AcuteMono.hasDerivAt_greenPrim`)
the second.  The bulk term is `∂_θ q₁ (q₂)' - (q₁)' ∂_θ q₂ = G Ẏ·u_α + F Ẏ·u_β - τ' s G`, since
`∂_θ q = Ẏ - τ' (cos t, sin t)` and `q' = -(G v_α + F v_β)`; and `τ' s = τ`
(`AcuteMono.tau_deriv_mul_sin`).  This proves `ObtuseCoreGreen` (Lemma 9.6.7 along `q`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory ObtuseFive FiveSofa
open AcuteMono (ULip KK dotA dotB hasDerivAt_greenPrim hasDerivAt_along_const)
open scoped NNReal Interval

/-- The time derivative `(q₂)'` of the inner corner height along the branch. -/
def WQ (θ t : ℝ) : ℝ := Ga θ (armO θ) t * sin (θ - t) - Fa θ (armO θ) t * sin t

theorem continuous_WQ {θ : ℝ} (hf : Continuous (armO θ)) : Continuous (WQ θ) := by
  have := continuous_Ga (θ := θ) hf
  have := continuous_Fa (θ := θ) hf
  unfold WQ; fun_prop

/-- The half core with the axis of symmetry taken out of the integral. -/
theorem coreO_eq {θ : ℝ} (hs : sin θ ≠ 0) (hf : Continuous (armO θ)) :
    coreO θ = Mid θ (armO θ) / 2 *
        (Q2 θ (armO θ) (θ / 2) - Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1)) +
      ∫ t in θ / 2..θ - (obtuseFivePhaseConstants θ).1, Q1 θ (armO θ) t * WQ θ t := by
  have hW := continuous_WQ hf
  have hQ := continuous_Q1 (θ := θ) hf
  have hQW : Continuous fun t => Q1 θ (armO θ) t * WQ θ t := hQ.mul hW
  have hint : ∫ t in θ / 2..θ - (obtuseFivePhaseConstants θ).1, WQ θ t =
      Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1) - Q2 θ (armO θ) (θ / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Q2 hs hf x)
      (hW.intervalIntegrable _ _)
  unfold coreO
  rw [intervalIntegral.integral_congr (g := fun t => -(Mid θ (armO θ) / 2) * WQ θ t +
      Q1 θ (armO θ) t * WQ θ t) (fun t _ => by simp only [WQ]; ring),
    intervalIntegral.integral_add ((hW.intervalIntegrable _ _).const_mul _)
      (hQW.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hint]
  ring

section Core

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po hfv

/-- `θ ↦ q₂(θ, b(θ))` is differentiable along the branch. -/
theorem differentiableAt_Q2_along {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsObtuseCornerVariation θ₀ Y₁ Y₂) {b : ℝ → ℝ} (hb : DifferentiableAt ℝ b θ₀)
    (hbI : b θ₀ ∈ Icc 0 θ₀) : DifferentiableAt ℝ (fun θ => Q2 θ (armO θ) (b θ)) θ₀ := by
  obtain ⟨-, hc0⟩ := trig_branch po hfv hθ
  have h2 : DifferentiableAt ℝ (fun θ => Y2 θ (armO θ) (b θ)) θ₀ :=
    (hY.2.2.2 _ hbI).differentiableAt.comp θ₀ (f := fun θ : ℝ => (θ, b θ))
      (differentiableAt_id.prodMk hb)
  have ht := (hasDerivAt_tan_half hc0).differentiableAt
  simp only [Q2]
  exact h2.sub ((hb.cos).add (ht.mul hb.sin))

variable (hG : GerverSimple) (hO : ObtuseSimple)
include hG hO

/-- **Green's formula for `∫ q₁ (q₂)'`** along the curve `q`. -/
theorem hasDerivAt_core_green {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁)
    {Y₁ Y₂ : ℝ → ℝ} (hY : IsObtuseCornerVariation θ₀ Y₁ Y₂) :
    HasDerivAt (fun θ => ∫ t in θ / 2..θ - (obtuseFivePhaseConstants θ).1,
        Q1 θ (armO θ) t * WQ θ t)
      ((∫ t in θ₀ / 2..θ₀ - (obtuseFivePhaseConstants θ₀).1,
          (Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t -
            tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t)) +
        Q1 θ₀ (armO θ₀) (θ₀ - (obtuseFivePhaseConstants θ₀).1) *
          deriv (fun θ => Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1)) θ₀ -
        Q1 θ₀ (armO θ₀) (θ₀ / 2) * deriv (fun θ => Q2 θ (armO θ) (θ / 2)) θ₀) θ₀ := by
  have OS := oSetup_branch po hfv hθ
  obtain ⟨hs0, hc0⟩ := trig_branch po hfv hθ
  have hf0 : Continuous (armO θ₀) := OS.hf
  have hSd := hasStrictFDerivAt_obtuseConst po hG hO hθ hne
  have hφd : DifferentiableAt ℝ (fun θ => (obtuseFivePhaseConstants θ).1) θ₀ :=
    hSd.differentiableAt.fst
  obtain ⟨ε, hε, hsU, hU1, hU2, hUt, hUi, hUa, hUr⟩ := family_ctxO po hfv hG hO hθ hne
  obtain ⟨hUY1, -, hUF, hUG⟩ :=
    ulip_YO po hfv hsU hU1 hU2 hUt hUi hUa hUr (by linarith [pi_pos, hθ.1])
  have hsn : Metric.ball θ₀ ε ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hε
  -- the interval
  set φ₀ := (obtuseFivePhaseConstants θ₀).1 with hφ₀
  have hφpos : 0 < φ₀ := OS.hφ
  have hφm : φ₀ < θ₀ / 2 := by linarith [OS.φ_lt_θφ]
  have hab : θ₀ / 2 < θ₀ - φ₀ := by linarith
  have hK : Icc (θ₀ / 2) (θ₀ - φ₀) ⊆ KK θ₀ :=
    Icc_subset_Icc (by linarith [pi_pos, hθ.1]) (by linarith)
  have hI : Icc (θ₀ / 2) (θ₀ - φ₀) ⊆ Icc 0 θ₀ :=
    Icc_subset_Icc (by linarith [pi_pos, hθ.1]) (by linarith)
  have hcosb : ∀ x ∈ KK θ₀, |cos x| ≤ 1 := fun x _ => abs_cos_le_one x
  have hsinb : ∀ x ∈ KK θ₀, |sin x| ≤ 1 := fun x _ => abs_sin_le_one x
  have hUX : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => Q1 θ (armO θ) t :=
    (hUY1.sub ((hUt.mul (AcuteMono.ULip.ofX hcosb)).sub (AcuteMono.ULip.ofX hsinb))).congr
      fun _ _ _ _ => rfl
  have hUW : ULip (Metric.ball θ₀ ε) (KK θ₀) WQ :=
    ((hUG.mul (AcuteMono.ULip.trig_sub lipschitzWith_sin abs_sin_le_one)).sub
      (hUF.mul (AcuteMono.ULip.ofX hsinb))).congr fun _ _ _ _ => rfl
  have hcont : ∀ θ ∈ Metric.ball θ₀ ε, Continuous (armO θ) := fun θ hθ' =>
    continuous_armO_of po hfv (hsU hθ').1
  have hG0 := continuous_Ga (θ := θ₀) hf0
  have hF0 := continuous_Fa (θ := θ₀) hf0
  have htan := hasDerivAt_tan_half hc0
  have hsin : ∀ t, HasDerivAt (fun θ => sin (θ - t)) (cos (θ₀ - t)) θ₀ := fun t =>
    ((hasDerivAt_id' θ₀).sub_const t).sin.congr_deriv (by simp)
  have hYc1 := hY.1
  have hYc2 := hY.2.1
  refine (hasDerivAt_greenPrim (X := fun θ t => Q1 θ (armO θ) t) (W := WQ)
    (E := fun θ t => Q2 θ (armO θ) t) (a := fun θ => θ / 2)
    (b := fun θ => θ - (obtuseFivePhaseConstants θ).1)
    (Xd := fun t => Y₁ t - 1 / cos (θ₀ / 2) ^ 2 / 2 * cos t)
    (Wd := fun t => GaDO θ₀ t * sin (θ₀ - t) + Ga θ₀ (armO θ₀) t * cos (θ₀ - t) -
      FaDO θ₀ t * sin t)
    (Xt := fun t => -(Ga θ₀ (armO θ₀) t * cos (θ₀ - t)) - Fa θ₀ (armO θ₀) t * cos t)
    (Ed := fun t => Y₂ t - 1 / cos (θ₀ / 2) ^ 2 / 2 * sin t)
    (S := brkO θ₀) hab ((hasDerivAt_id θ₀).div_const 2)
    ((hasDerivAt_id θ₀).sub hφd.hasDerivAt) hsn (hUX.mono subset_rfl hK)
    (hUW.mono subset_rfl hK)
    (fun θ hθ' => continuous_Q1 (hcont θ hθ')) (fun θ hθ' => continuous_WQ (hcont θ hθ'))
    (fun t ht => ?_) (fun t _ => ?_) (brkO_countable θ₀) (fun t ht _ => ?_)
    (fun t _ htS => ?_) (fun t _ htS => ?_) (fun t _ _ => hasDerivAt_Q1 hs0 hf0 t)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ (fun t ht _ => ?_)).congr_deriv ?_
  · -- joint continuity of `q₁`
    have h1 := (hY.2.2.1 t (hI ht)).continuousAt
    simp only [Q1]
    exact h1.sub (((continuousAt_tan_half_fst hc0).mul (by fun_prop)).sub (by fun_prop))
  · -- joint continuity of `(q₂)'`
    have hGj := continuousAt_Ga_jointO po hfv hθ hne t
    have hFj := continuousAt_Fa_jointO po hfv hθ hne t
    simp only [WQ]
    exact (hGj.mul (by fun_prop)).sub (hFj.mul (by fun_prop))
  · -- `∂_θ q₁`
    have h := (hasDerivAt_along_const (hY.2.2.1 t (hI ht))).sub
      ((htan.mul_const (cos t)).sub_const (sin t))
    exact h.congr_deriv (by ring)
  · -- `∂_θ (q₂)'`
    have hGd := (hasDerivAt_Ga_fixedO po hfv hG hO hθ hne htS).1
    have hFd := (hasDerivAt_Fa_fixedO po hfv hG hO hθ hne htS).1
    exact ((hGd.mul (hsin t)).sub (hFd.mul_const (sin t))).congr_deriv (by ring)
  · -- continuity of `∂_θ (q₂)'` in time
    have hGc := (hasDerivAt_Ga_fixedO po hfv hG hO hθ hne htS).2
    have hFc := (hasDerivAt_Fa_fixedO po hfv hG hO hθ hne htS).2
    exact ((hGc.mul (by fun_prop)).add (hG0.continuousAt.mul (by fun_prop))).sub
      (hFc.mul (by fun_prop))
  · -- the primitive relation for `q₂`
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ hθ' u _ v _
    have hfθ := continuous_armO_of po hfv hθ'
    have hsθ := (trig_branch po hfv hθ').1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Q2 hsθ hfθ x)
      ((continuous_WQ hfθ).intervalIntegrable _ _)).symm
  · -- `∂_θ q₂`
    have h := (hasDerivAt_along_const (hY.2.2.2 t (hI (Ioo_subset_Icc_self ht)))).sub
      ((htan.mul_const (sin t)).const_add (cos t))
    exact h.congr_deriv (by ring)
  · -- the bulk term
    have hbulk : ∀ t, (Y₁ t - 1 / cos (θ₀ / 2) ^ 2 / 2 * cos t) * WQ θ₀ t -
        (-(Ga θ₀ (armO θ₀) t * cos (θ₀ - t)) - Fa θ₀ (armO θ₀) t * cos t) *
          (Y₂ t - 1 / cos (θ₀ / 2) ^ 2 / 2 * sin t) =
        Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t -
          tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t := fun t => by
      have e : sin θ₀ = sin (θ₀ - t) * cos t + cos (θ₀ - t) * sin t := by
        rw [← sin_add]; ring_nf
      have hτ := AcuteMono.tau_deriv_mul_sin hc0
      simp only [WQ, dotA, dotB]
      linear_combination (-(Ga θ₀ (armO θ₀) t)) * hτ +
        (1 / cos (θ₀ / 2) ^ 2 / 2 * Ga θ₀ (armO θ₀) t) * e
    simp only [hbulk]
    rfl

/-- **Green's formula for the half core** along the branch (`ObtuseCoreGreen`). -/
theorem obtuseCoreGreen : ObtuseCoreGreen := by
  intro θ₀ hθ hne _ Y₁ Y₂ hY
  have OS := oSetup_branch po hfv hθ
  obtain ⟨hs0, hc0⟩ := trig_branch po hfv hθ
  have hf0 : Continuous (armO θ₀) := OS.hf
  have hSd := hasStrictFDerivAt_obtuseConst po hG hO hθ hne
  have hφd : DifferentiableAt ℝ (fun θ => (obtuseFivePhaseConstants θ).1) θ₀ :=
    hSd.differentiableAt.fst
  have hφpos : 0 < (obtuseFivePhaseConstants θ₀).1 := OS.hφ
  have hφm : (obtuseFivePhaseConstants θ₀).1 < θ₀ / 2 := by linarith [OS.φ_lt_θφ]
  have h0 : 0 < θ₀ := by linarith [pi_pos, hθ.1]
  -- the decomposition near `θ₀`
  have heq : coreO =ᶠ[𝓝 θ₀] fun θ => Mid θ (armO θ) / 2 *
        (Q2 θ (armO θ) (θ / 2) - Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1)) +
      ∫ t in θ / 2..θ - (obtuseFivePhaseConstants θ).1, Q1 θ (armO θ) t * WQ θ t := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ hθ'
    exact coreO_eq (trig_branch po hfv hθ').1 (continuous_armO_of po hfv hθ')
  have hM := (hasDerivAt_MidO po hfv hθ hY).div_const 2
  have hda := differentiableAt_Q2_along po hfv hθ hY (b := fun θ => θ / 2)
    (differentiableAt_id.div_const 2) ⟨by linarith, by linarith⟩
  have hdb := differentiableAt_Q2_along po hfv hθ hY
    (b := fun θ => θ - (obtuseFivePhaseConstants θ).1) (differentiableAt_id.sub hφd)
    ⟨by linarith, by linarith⟩
  have hgr := hasDerivAt_core_green po hfv hG hO hθ hne hY
  refine ((hM.mul (hda.hasDerivAt.sub hdb.hasDerivAt)).add hgr).congr_of_eventuallyEq heq
    |>.congr_deriv ?_
  -- the target
  have hW := continuous_WQ hf0
  have hint : ∫ t in θ₀ / 2..θ₀ - (obtuseFivePhaseConstants θ₀).1, WQ θ₀ t =
      Q2 θ₀ (armO θ₀) (θ₀ - (obtuseFivePhaseConstants θ₀).1) - Q2 θ₀ (armO θ₀) (θ₀ / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Q2 hs0 hf0 x)
      (hW.intervalIntegrable _ _)
  have hG0 := continuous_Ga (θ := θ₀) hf0
  have hF0 := continuous_Fa (θ := θ₀) hf0
  have hYc1 := hY.1
  have hYc2 := hY.2.1
  have hP : Continuous fun t => Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t +
      Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t - tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t := by
    unfold dotA dotB; fun_prop
  have hT : (∫ t in θ₀ / 2..θ₀ - (obtuseFivePhaseConstants θ₀).1,
      (-(midDotO θ₀ Y₁ / 2) *
          (Ga θ₀ (armO θ₀) t * sin (θ₀ - t) - Fa θ₀ (armO θ₀) t * sin t) +
        Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t -
        tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t)) =
      -(midDotO θ₀ Y₁ / 2) * (Q2 θ₀ (armO θ₀) (θ₀ - (obtuseFivePhaseConstants θ₀).1) -
        Q2 θ₀ (armO θ₀) (θ₀ / 2)) +
      ∫ t in θ₀ / 2..θ₀ - (obtuseFivePhaseConstants θ₀).1,
        (Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t -
          tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t) := by
    rw [intervalIntegral.integral_congr (g := fun t => -(midDotO θ₀ Y₁ / 2) * WQ θ₀ t +
        (Ga θ₀ (armO θ₀) t * dotA θ₀ Y₁ Y₂ t + Fa θ₀ (armO θ₀) t * dotB Y₁ Y₂ t -
          tan (θ₀ / 2) * Ga θ₀ (armO θ₀) t)) (fun t _ => by simp only [WQ]; ring),
      intervalIntegral.integral_add ((hW.intervalIntegrable _ _).const_mul _)
        (hP.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hint]
  rw [hT]
  simp only [Pi.sub_apply]
  ring

end Core

end AngledSofa.ObtuseMono
