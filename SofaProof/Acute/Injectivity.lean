import SofaProof.Acute.ODE

/-!
# Theorem 7.4.3 (injectivity) from Proposition 7.3.2

`thm743_density`: every cap with the conclusions `DensityBounds` of Proposition 7.3.2 satisfies
the curvature bounds `CurvBounds`: `f, g ≥ 1/s` on `[0, ω]`, `f > 1/s` on `(0, ω]` and
`g > 1/s` on `[0, ω)`. With Proposition 7.3.2 this gives `Thm743` (`thm743_of`).

The proof follows the printed one. Put `F = (f − τ)/s`, `G = (g − τ)/s`. Proposition 7.3.2 reads
`s F' ≥ cF + Ψ(G)` and `−s G' ≥ cG + Ψ(F)` with `Ψ(X) = 1 + X − Λ(X)`. The negative parts
`U = max(−F, 0)`, `V = max(−G, 0)` satisfy the hypotheses of Lemma 7.4.1 with `a = c/s`,
`b = (1 − c/2)/s` (in the unnormalized time `t`), and `ω ≤ θ ≤ π s/(2 + c) ≤ T*` by
Lemma 7.4.2. So `U = V = 0`; in the equality case a nonzero pair would force `(1 + c) V = 1`
in the interior, contrary to `V(ω) = 0`. Then `s F' ≥ 1/2` gives strictness.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## Nonnegativity of the arms -/

/-- `f⁻ ≥ 0`: the α-contact lies on the outer α-wall behind the outer corner. -/
theorem armFm_nonneg (hs : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    0 ≤ armFm θ K t := by
  have hm := le_supportFn hK (vtxM_mem hK hne (al θ t)) (be t)
  have e : ⟪vtxM K (al θ t), u (be t)⟫ =
      supportFn K (al θ t) * cos θ + edgeMin K (al θ t) * sin θ := by
    rw [vtxM, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_u_al_u_be,
      inner_v_al_u_be]
  have hy := inner_outerC_v_al hs.ne' K t
  rw [armFm, inner_sub_left, hy, inner_vtxM_v, sub_nonneg, le_div_iff₀ hs]
  linarith

/-- `g⁺ ≥ 0`: the β-contact lies on the outer β-wall beyond the outer corner. -/
theorem armGp_nonneg (hs : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    0 ≤ armGp θ K t := by
  have hm := le_supportFn hK (vtxP_mem hK hne (be t)) (al θ t)
  have e : ⟪vtxP K (be t), u (al θ t)⟫ =
      supportFn K (be t) * cos θ - edgeMax K (be t) * sin θ := by
    rw [vtxP, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_u_be_u_al,
      inner_v_be_u_al]; ring
  have hy := inner_outerC_v_be hs.ne' K t
  rw [armGp, inner_sub_left, hy, inner_vtxP_v, sub_nonneg, div_le_iff₀ hs]
  linarith

/-! ## Auxiliary facts -/

/-- Absolute continuity is preserved by `x ↦ max x 0`. -/
theorem AbsolutelyContinuousOnInterval.max_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => max (f t) 0) a b := by
  unfold AbsolutelyContinuousOnInterval at *
  apply squeeze_zero (fun E => Finset.sum_nonneg fun i _ => dist_nonneg) (fun E => ?_) hf
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

/-- A nonnegative function vanishing at `t` has `deriv = 0` there. -/
theorem deriv_eq_zero_of_nonneg_of_eq_zero {U : ℝ → ℝ} {t : ℝ} (h0 : ∀ x, 0 ≤ U x)
    (ht : U t = 0) : deriv U t = 0 := by
  by_cases hd : DifferentiableAt ℝ U t
  · have : IsLocalMin U t := Filter.Eventually.of_forall fun x => ht ▸ h0 x
    exact this.deriv_eq_zero
  · exact deriv_zero_of_not_differentiableAt hd

/-- `Ψ(X) = 1 + X − Λ(X)`. For `X ≥ −V` with `0 ≤ V ≤ 1`, `Ψ(X) ≥ 1/2 − 3V/2`. -/
theorem psi_ge {X V : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hX : -V ≤ X) :
    1 / 2 - 3 / 2 * V ≤ 1 + X - Λ X := by
  rw [Λ]
  have : max |X| ((1 + |X|) / 2) ≤ 1 + X - (1 / 2 - 3 / 2 * V) := by
    rcases le_or_gt 0 X with h | h
    · rw [abs_of_nonneg h]; exact max_le (by linarith) (by linarith)
    · rw [abs_of_neg h]; exact max_le (by linarith) (by linarith)
  linarith

/-- `Ψ(X) ≥ 1/2` for `X ≥ 0`. -/
theorem psi_ge_half {X : ℝ} (hX : 0 ≤ X) : 1 / 2 ≤ 1 + X - Λ X := by
  have := psi_ge le_rfl zero_le_one (by linarith : -(0 : ℝ) ≤ X)
  linarith

/-- `T* ≥ π/(2(a + b))` for `a ≥ 0`, `b > 0`. -/
theorem quarterTime_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    π / (2 * (a + b)) ≤ quarterTime a b := by
  have hpi := pi_pos
  have hden : ∀ ϕ ∈ Icc (0 : ℝ) (π / 2), b ≤ b + a * sin (2 * ϕ) := fun ϕ hϕ => by
    have : 0 ≤ sin (2 * ϕ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hϕ.1])
      (by linarith [hϕ.2])
    nlinarith
  have hint : IntervalIntegrable (fun ϕ => 1 / (b + a * sin (2 * ϕ))) volume 0 (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun ϕ hϕ => ?_
    exact (hb.trans_le (hden ϕ hϕ)).ne'
  have hle : ∫ ϕ in (0 : ℝ)..(π / 2), 1 / (a + b) ≤ quarterTime a b := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint ?_
    intro ϕ hϕ
    have h1 := hden ϕ hϕ
    have h2 : sin (2 * ϕ) ≤ 1 := sin_le_one _
    exact one_div_le_one_div_of_le (hb.trans_le h1) (by nlinarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  convert hle using 1
  field_simp

/-- `θ (2 + cos θ) ≤ π sin θ` for `0 < θ ≤ π/2` (Lemma 7.4.2). -/
theorem theta_two_add_cos_le (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    θ * (2 + cos θ) ≤ π * sin θ := by
  obtain ⟨hM, -, -, -, -, hb⟩ := lemma742
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have h := (hb (cos θ) ⟨hc0, cos_le_one θ⟩).2.2
  rw [hM θ ⟨hθ0, hθ1⟩, div_div_eq_mul_div, div_le_iff₀ hs] at h
  linarith

/-- `τ ≤ 1/s` for `0 < θ ≤ π/2`. -/
theorem tan_half_le_inv_sin (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : tan (θ / 2) ≤ 1 / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩
  rw [tan_half_eq_of_sin_ne_zero hs.ne']
  exact div_le_div_of_nonneg_right (by linarith) hs.le

/-! ## Theorem 7.4.3 -/

/-- **Theorem 7.4.3** (injectivity): for `0 < ω ≤ θ ≤ π/2`, every cap as in Proposition 7.3.2
(with the conclusions `DensityBounds`) satisfies `f, g ≥ 1/s` on `[0, ω]`, `f > 1/s` on `(0, ω]`
and `g > 1/s` on `[0, ω)`. -/
def Thm743Density : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → DensityBounds θ ω K → CurvBounds θ ω K

theorem thm743_density : Thm743Density := by
  intro θ ω K hs h
  have hθ0 := hs.θ_pos
  have hθ1 := hs.θ_le
  have hω0 := hs.ω_pos
  have hωθ := hs.ω_le
  have hpi := pi_pos
  have hsn : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hc1 : cos θ ≤ 1 := cos_le_one θ
  have hτ : tan (θ / 2) * (1 + cos θ) = sin θ := tan_half_mul_one_add_cos hsn.ne'
  have hτs : tan (θ / 2) ≤ 1 / sin θ := tan_half_le_inv_sin hθ0 hθ1
  have hsi : 0 < (sin θ)⁻¹ := inv_pos.2 hsn
  have hK := h.isCap
  -- the normalized arms and their negative parts
  set F : ℝ → ℝ := fun t => (sin θ)⁻¹ * (armFm θ K t - tan (θ / 2)) with hF
  set G : ℝ → ℝ := fun t => (sin θ)⁻¹ * (armGp θ K t - tan (θ / 2)) with hG
  set U : ℝ → ℝ := fun t => max (-F t) 0 with hU
  set V : ℝ → ℝ := fun t => max (-G t) 0 with hV
  have hf0 : ∀ t, 0 ≤ armFm θ K t := armFm_nonneg hsn hK.isCompact hK.nonempty
  have hg0 : ∀ t, 0 ≤ armGp θ K t := armGp_nonneg hsn hK.isCompact hK.nonempty
  have hU0' : ∀ t, 0 ≤ U t := fun t => le_max_right _ _
  have hV0' : ∀ t, 0 ≤ V t := fun t => le_max_right _ _
  -- `(1 + c)(−F) = 1 − (1 + c) f / s ≤ 1`
  have hnegF : ∀ t, (1 + cos θ) * (-F t) ≤ 1 := by
    intro t
    have e : (1 + cos θ) * (-F t) = 1 - (1 + cos θ) * armFm θ K t / sin θ := by
      simp only [hF]; field_simp; linarith [hτ]
    rw [e]; have := hf0 t
    have : 0 ≤ (1 + cos θ) * armFm θ K t / sin θ := by positivity
    linarith
  have hnegG : ∀ t, (1 + cos θ) * (-G t) ≤ 1 := by
    intro t
    have e : (1 + cos θ) * (-G t) = 1 - (1 + cos θ) * armGp θ K t / sin θ := by
      simp only [hG]; field_simp; linarith [hτ]
    rw [e]; have := hg0 t
    have : 0 ≤ (1 + cos θ) * armGp θ K t / sin θ := by positivity
    linarith
  have hU1 : ∀ t, (1 + cos θ) * U t ≤ 1 := fun t => by
    rcases le_total (-F t) 0 with h' | h'
    · simp only [hU, max_eq_right h']; linarith
    · simp only [hU, max_eq_left h']; exact hnegF t
  have hV1 : ∀ t, (1 + cos θ) * V t ≤ 1 := fun t => by
    rcases le_total (-G t) 0 with h' | h'
    · simp only [hV, max_eq_right h']; linarith
    · simp only [hV, max_eq_left h']; exact hnegG t
  have hUle1 : ∀ t, U t ≤ 1 := fun t => by nlinarith [hU1 t, hU0' t]
  have hVle1 : ∀ t, V t ≤ 1 := fun t => by nlinarith [hV1 t, hV0' t]
  -- absolute continuity
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => tan (θ / 2)) 0 ω :=
    (LipschitzWith.const (tan (θ / 2))).lipschitzOnWith.absolutelyContinuousOnInterval
  have hFac : AbsolutelyContinuousOnInterval F 0 ω :=
    (h.absCont_f.fun_sub hconst).const_mul (sin θ)⁻¹
  have hGac : AbsolutelyContinuousOnInterval G 0 ω :=
    (h.absCont_g.fun_sub hconst).const_mul (sin θ)⁻¹
  have hUac : AbsolutelyContinuousOnInterval U 0 ω :=
    AbsolutelyContinuousOnInterval.max_zero hFac.fun_neg
  have hVac : AbsolutelyContinuousOnInterval V 0 ω :=
    AbsolutelyContinuousOnInterval.max_zero hGac.fun_neg
  have hFc : ContinuousOn F (Icc 0 ω) := by
    simpa [uIcc_of_le hω0.le] using hFac.continuousOn
  have hGc : ContinuousOn G (Icc 0 ω) := by
    simpa [uIcc_of_le hω0.le] using hGac.continuousOn
  -- endpoint values
  have hF0 : F 0 = cos θ / sin θ ^ 2 := by
    simp only [hF, h.f_zero, tan_half_eq_of_sin_ne_zero hsn.ne']; field_simp; ring
  have hGω : G ω = cos θ / sin θ ^ 2 := by
    simp only [hG, h.g_end, tan_half_eq_of_sin_ne_zero hsn.ne']; field_simp; ring
  have hcs : 0 ≤ cos θ / sin θ ^ 2 := by positivity
  have hUz : U 0 = 0 := by simp only [hU, hF0]; exact max_eq_right (by linarith)
  have hVz : V ω = 0 := by simp only [hV, hGω]; exact max_eq_right (by linarith)
  -- Proposition 7.3.2 in normalized form: `s F' ≥ cF + Ψ(G)`, `−s G' ≥ cG + Ψ(F)`
  have hkey : ∀ x y : ℝ, cos θ / sin θ * x + mθ θ y =
      cos θ * ((sin θ)⁻¹ * (x - tan (θ / 2))) +
        (1 + (sin θ)⁻¹ * (y - tan (θ / 2)) - Λ ((sin θ)⁻¹ * (y - tan (θ / 2)))) := by
    intro x y
    simp only [mθ, kθ]
    rw [div_eq_inv_mul (y - tan (θ / 2))]
    field_simp
    linear_combination hτ
  have hdF : ∀ t, deriv F t = (sin θ)⁻¹ * deriv (armFm θ K) t := fun t => by
    simp only [hF]; rw [deriv_const_mul_field, deriv_sub_const]
  have hdG : ∀ t, deriv G t = (sin θ)⁻¹ * deriv (armGp θ K) t := fun t => by
    simp only [hG]; rw [deriv_const_mul_field, deriv_sub_const]
  have hFd : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω →
      (sin θ)⁻¹ * (cos θ * F t + (1 + G t - Λ (G t))) ≤ deriv F t := by
    filter_upwards [h.deriv_f] with t hd ht
    rw [hdF, ← hkey]
    exact mul_le_mul_of_nonneg_left (hd ht) hsi.le
  have hGd : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω →
      (sin θ)⁻¹ * (cos θ * G t + (1 + F t - Λ (F t))) ≤ -deriv G t := by
    filter_upwards [h.deriv_g] with t hd ht
    rw [hdG, ← hkey, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hd ht) hsi.le
  -- the negative parts near an interior point where they are positive
  have hUev : ∀ t ∈ Ioo 0 ω, 0 < U t → U =ᶠ[𝓝 t] fun x => -F x := by
    intro t ht hUt
    have hFt : F t < 0 := by
      by_contra hc; replace hc := not_lt.1 hc
      simp only [hU, max_eq_right (by linarith : -F t ≤ 0), lt_irrefl] at hUt
    have hca : ContinuousAt F t := hFc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hca.eventually (gt_mem_nhds hFt)] with x hx
    exact max_eq_left (by linarith)
  have hVev : ∀ t ∈ Ioo 0 ω, 0 < V t → V =ᶠ[𝓝 t] fun x => -G x := by
    intro t ht hVt
    have hGt : G t < 0 := by
      by_contra hc; replace hc := not_lt.1 hc
      simp only [hV, max_eq_right (by linarith : -G t ≤ 0), lt_irrefl] at hVt
    have hca : ContinuousAt G t := hGc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hca.eventually (gt_mem_nhds hGt)] with x hx
    exact max_eq_left (by linarith)
  have hUpos : ∀ t, 0 < U t → U t = -F t := fun t hUt => by
    rcases le_total (-F t) 0 with h' | h'
    · simp only [hU, max_eq_right h', lt_irrefl] at hUt
    · simp only [hU, max_eq_left h']
  have hVpos : ∀ t, 0 < V t → V t = -G t := fun t hVt => by
    rcases le_total (-G t) 0 with h' | h'
    · simp only [hV, max_eq_right h', lt_irrefl] at hVt
    · simp only [hV, max_eq_left h']
  have hGV : ∀ t, -V t ≤ G t := fun t => by simp only [hV]; linarith [le_max_left (-G t) 0]
  have hFU : ∀ t, -U t ≤ F t := fun t => by simp only [hU]; linarith [le_max_left (-F t) 0]
  have hUd : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → 0 < U t →
      deriv U t ≤ (sin θ)⁻¹ * (cos θ * U t - 1 / 2 + 3 / 2 * V t) := by
    filter_upwards [hFd] with t hd ht hUt
    rw [(hUev t ht hUt).deriv_eq, deriv.fun_neg, hUpos t hUt]
    have hp := psi_ge (hV0' t) (hVle1 t) (hGV t)
    have := hd ht
    have : (sin θ)⁻¹ * (cos θ * F t + (1 / 2 - 3 / 2 * V t)) ≤ deriv F t :=
      (mul_le_mul_of_nonneg_left (by linarith) hsi.le).trans this
    linarith
  have hVd : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → 0 < V t →
      -deriv V t ≤ (sin θ)⁻¹ * (cos θ * V t - 1 / 2 + 3 / 2 * U t) := by
    filter_upwards [hGd] with t hd ht hVt
    rw [(hVev t ht hVt).deriv_eq, deriv.fun_neg, neg_neg, hVpos t hVt]
    have hp := psi_ge (hU0' t) (hUle1 t) (hFU t)
    have := hd ht
    have : (sin θ)⁻¹ * (cos θ * G t + (1 / 2 - 3 / 2 * U t)) ≤ -deriv G t :=
      (mul_le_mul_of_nonneg_left (by linarith) hsi.le).trans this
    linarith
  -- the hypotheses of Lemma 7.4.1 with `a = c/s`, `b = (1 − c/2)/s`
  set a := cos θ / sin θ with ha
  set b := (1 - cos θ / 2) / sin θ with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 < b := div_pos (by linarith) hsn
  have hUlin : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → deriv U t ≤ a * U t + b * V t := by
    filter_upwards [hUd] with t hd ht
    have hr : 0 ≤ a * U t + b * V t := by
      have := hU0' t; have := hV0' t; positivity
    rcases (hU0' t).lt_or_eq with hUt | hUt
    · refine (hd ht hUt).trans ?_
      have h1 := hV1 t
      rw [add_mul, one_mul] at h1
      have h2 : cos θ * U t - 1 / 2 + 3 / 2 * V t ≤ cos θ * U t + (1 - cos θ / 2) * V t := by
        linarith
      calc _ ≤ (sin θ)⁻¹ * (cos θ * U t + (1 - cos θ / 2) * V t) :=
            mul_le_mul_of_nonneg_left h2 hsi.le
        _ = a * U t + b * V t := by simp only [ha, hb]; ring
    · rw [deriv_eq_zero_of_nonneg_of_eq_zero hU0' hUt.symm]; exact hr
  have hVlin : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → -deriv V t ≤ a * V t + b * U t := by
    filter_upwards [hVd] with t hd ht
    have hr : 0 ≤ a * V t + b * U t := by
      have := hU0' t; have := hV0' t; positivity
    rcases (hV0' t).lt_or_eq with hVt | hVt
    · refine (hd ht hVt).trans ?_
      have h1 := hU1 t
      rw [add_mul, one_mul] at h1
      have h2 : cos θ * V t - 1 / 2 + 3 / 2 * U t ≤ cos θ * V t + (1 - cos θ / 2) * U t := by
        linarith
      calc _ ≤ (sin θ)⁻¹ * (cos θ * V t + (1 - cos θ / 2) * U t) :=
            mul_le_mul_of_nonneg_left h2 hsi.le
        _ = a * V t + b * U t := by simp only [ha, hb]; ring
    · rw [deriv_eq_zero_of_nonneg_of_eq_zero hV0' hVt.symm, neg_zero]; exact hr
  -- the available time: `ω ≤ θ ≤ π s/(2 + c) ≤ T*`
  have hT : ω ≤ quarterTime a b := by
    refine le_trans ?_ (quarterTime_ge ha0 hb0)
    have e : π / (2 * (a + b)) = π * sin θ / (2 + cos θ) := by
      have h2 : 2 + cos θ ≠ 0 := by linarith
      have e' : cos θ / sin θ + (1 - cos θ / 2) / sin θ = (2 + cos θ) / (2 * sin θ) := by
        field_simp; ring
      simp only [ha, hb]
      rw [e']
      field_simp
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [theta_two_add_cos_le hθ0 hθ1]
  have hnn : ∀ t ∈ Icc 0 ω, 0 ≤ U t ∧ 0 ≤ V t := fun t _ => ⟨hU0' t, hV0' t⟩
  -- `U = V = 0`
  have hzero : ∀ t ∈ Icc 0 ω, U t = 0 ∧ V t = 0 := by
    rcases hT.lt_or_eq with hlt | heq
    · exact lemma741 a b ω U V hb0 hω0.le hUac hVac hnn hUz hVz hUlin hVlin (Or.inr hlt)
    · by_contra hne
      push Not at hne
      obtain ⟨t₀, ht₀, hne'⟩ := hne
      have hne'' : ∃ t ∈ Icc 0 ω, U t ≠ 0 ∨ V t ≠ 0 := by
        refine ⟨t₀, ht₀, ?_⟩
        by_cases hU' : U t₀ = 0
        · exact Or.inr (hne' hU')
        · exact Or.inl hU'
      obtain ⟨heqae, hpos⟩ := lemma741Eq a b ω U V hb0 hω0.le hUac hVac hnn hUz hVz hUlin hVlin
        (by positivity) heq hne''
      -- equality forces `(1 + c) V ≥ 1` almost everywhere in the interior
      have hVge : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → 1 ≤ (1 + cos θ) * V t := by
        filter_upwards [heqae, hUd] with t he hd ht
        have e1 := (he ht).1
        have e2 := hd ht (hpos t ht).1
        rw [e1] at e2
        have e3 : (sin θ)⁻¹ * (cos θ * U t + (1 - cos θ / 2) * V t) ≤
            (sin θ)⁻¹ * (cos θ * U t - 1 / 2 + 3 / 2 * V t) := by
          calc _ = a * U t + b * V t := by simp only [ha, hb]; ring
            _ ≤ _ := e2
        have e4 := le_of_mul_le_mul_left e3 hsi
        nlinarith
      -- but `V(ω) = 0` and `V` is continuous
      have hVc : ContinuousWithinAt V (Icc 0 ω) ω := by
        have := hVac.continuousOn
        rw [uIcc_of_le hω0.le] at this
        exact this ω ⟨hω0.le, le_rfl⟩
      have hev : ∀ᶠ t in 𝓝[≤] ω, (1 + cos θ) * V t < 1 := by
        rw [← nhdsWithin_Icc_eq_nhdsLE hω0]
        have hc : ContinuousWithinAt (fun t => (1 + cos θ) * V t) (Icc 0 ω) ω :=
          continuousWithinAt_const.mul hVc
        exact hc.eventually (gt_mem_nhds (by
          show (1 + cos θ) * V ω < 1; rw [hVz, mul_zero]; exact one_pos))
      obtain ⟨l, hl, hlsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (show ω - ω / 2 < ω by
        linarith)).1 hev
      set l' := max l 0
      have hl' : l' < ω := max_lt hl hω0
      have hmeas : volume (Ioo l' ω) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hVge] with t ht htm
        have h1 := ht ⟨(le_max_right l 0).trans_lt htm.1, htm.2⟩
        have h2 := hlsub ⟨(le_max_left l 0).trans_lt htm.1, htm.2.le⟩
        exact absurd h1 (not_le.2 h2)
      rw [Real.volume_Ioo] at hmeas
      exact absurd hmeas (ENNReal.ofReal_pos.2 (by linarith)).ne'
  -- `F, G ≥ 0`, hence `s F' ≥ 1/2` and `−s G' ≥ 1/2`
  have hFnn : ∀ t ∈ Icc 0 ω, 0 ≤ F t := fun t ht => by
    have := (hzero t ht).1
    simp only [hU] at this
    linarith [max_eq_right_iff.1 this]
  have hGnn : ∀ t ∈ Icc 0 ω, 0 ≤ G t := fun t ht => by
    have := (hzero t ht).2
    simp only [hV] at this
    linarith [max_eq_right_iff.1 this]
  have hFd' : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → (sin θ)⁻¹ * (1 / 2) ≤ deriv F t := by
    filter_upwards [hFd] with t hd ht
    have hFt := hFnn t (Ioo_subset_Icc_self ht)
    have hGt := hGnn t (Ioo_subset_Icc_self ht)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hsi.le) (hd ht)
    have := psi_ge_half hGt
    have : 0 ≤ cos θ * F t := mul_nonneg hc0 hFt
    linarith
  have hGd' : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → (sin θ)⁻¹ * (1 / 2) ≤ -deriv G t := by
    filter_upwards [hGd] with t hd ht
    have hFt := hFnn t (Ioo_subset_Icc_self ht)
    have hGt := hGnn t (Ioo_subset_Icc_self ht)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hsi.le) (hd ht)
    have := psi_ge_half hFt
    have : 0 ≤ cos θ * G t := mul_nonneg hc0 hGt
    linarith
  have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  have hneω : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ ω := by rw [ae_iff]; simp
  -- strictness
  have hFgt : ∀ t ∈ Ioc 0 ω, F 0 < F t := by
    intro t ht
    have hac : AbsolutelyContinuousOnInterval F 0 t := hFac.mono (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hω0.le]; exact Icc_subset_Icc le_rfl ht.2)
    have e := hac.integral_deriv_eq_sub
    have hle : ∫ _ in (0 : ℝ)..t, (sin θ)⁻¹ * (1 / 2) ≤ ∫ x in (0 : ℝ)..t, deriv F x := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1.le intervalIntegrable_const
        hac.intervalIntegrable_deriv ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hFd', hne0, hneω] with x hx h0 hω hxI
      exact hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), lt_of_le_of_ne (hxI.2.trans ht.2) hω⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, e] at hle
    have : 0 < t * ((sin θ)⁻¹ * (1 / 2)) := by have := ht.1; positivity
    linarith
  have hGgt : ∀ t ∈ Ico 0 ω, G ω < G t := by
    intro t ht
    have hac : AbsolutelyContinuousOnInterval G t ω := hGac.mono (by
      rw [uIcc_of_le ht.2.le, uIcc_of_le hω0.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have e := hac.integral_deriv_eq_sub
    have hle : ∫ x in t..ω, deriv G x ≤ ∫ _ in t..ω, -((sin θ)⁻¹ * (1 / 2)) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.2.le hac.intervalIntegrable_deriv
        intervalIntegrable_const ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hGd', hne0, hneω] with x hx h0 hω hxI
      have := hx ⟨lt_of_le_of_ne (ht.1.trans hxI.1) (Ne.symm h0), lt_of_le_of_ne hxI.2 hω⟩
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, e] at hle
    have : 0 < (ω - t) * ((sin θ)⁻¹ * (1 / 2)) := by
      have : 0 < ω - t := by linarith [ht.2]
      positivity
    linarith
  have hfgt : ∀ t ∈ Ioc 0 ω, 1 / sin θ < armFm θ K t := fun t ht => by
    have := hFgt t ht
    simp only [hF] at this
    rw [← h.f_zero]
    have := lt_of_mul_lt_mul_left this hsi.le
    linarith
  have hggt : ∀ t ∈ Ico 0 ω, 1 / sin θ < armGp θ K t := fun t ht => by
    have := hGgt t ht
    simp only [hG] at this
    rw [← h.g_end]
    have := lt_of_mul_lt_mul_left this hsi.le
    linarith
  exact
    { toDensityBounds := h
      f_ge := fun t ht => by
        rcases ht.1.lt_or_eq with h0 | h0
        · exact (hfgt t ⟨h0, ht.2⟩).le
        · rw [← h0, h.f_zero]
      g_ge := fun t ht => by
        rcases ht.2.lt_or_eq with h0 | h0
        · exact (hggt t ⟨ht.1, h0⟩).le
        · rw [h0, h.g_end]
      f_gt := hfgt
      g_gt := hggt }

/-- **Theorem 7.4.3** in the form of `Interfaces.lean`, from Proposition 7.3.2. -/
theorem thm743_of (h : Prop732) : Thm743 :=
  fun θ ω K hs hK => thm743_density θ ω K hs (h θ ω K hs hK)

end AngledSofa.Acute
