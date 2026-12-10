import SofaProof.ObtuseFive.RegEnd1

/-!
# The regularized system at the endpoint: values and first derivatives

At the base point `b = ((θ₂, 0), (t₂, λ₃))` of `RegEnd1.lean` we compute what the regularized
pivot of Section 16.4.1 needs ("Since `k_L = O(L²)` and `∫ W_L = 2L/3 + O(L³)`, (16.2) yields
`u = O(L²)`, `v = 1 + 2 z₀ L/3 + O(L²)`"):

* `f(t₂) = τ`, `g(t₂) = τ + s` (`fI_base`, `gI_base`), so `Mreg b = 0` and `jq b = 0`;
* the derivative of `L ↦ I/L²` at `L = 0` is `-e/(3s)`, `e = 1/2 + cos θ₂` (`MIreg_lineL`, by
  l'Hôpital's rule: `I/L³ → Y'(t₂)/3` and `Y'(t₂) = -e/s`);
* the derivative of `L ↦ R` at `L = 0` is `Y(t₂) = 0` (`MRreg_lineL`);
* the derivative of `L ↦ J_O` at `L = 0` vanishes (`jq_lineL`; "along the middle flow the time
  remaining decreases at unit speed", Lemma 16.4.1);
* the derivatives of the three functions along the zero-length slice (`*_lineS`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ThreePhaseMatch

local notation "Q" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ## The base point -/

/-- `λ₃ = lam3 θ₂ t₂`. -/
def lam₀ : ℝ := lam3 θ₂ ObtuseMono.t₂

/-- The base point `((θ₂, 0), (t₂, λ₃))`. -/
def bQ : Q := ((θ₂, 0), (ObtuseMono.t₂, lam₀))

theorem bQ_mem : bQ ∈ UQ := θ₂_mem_W

theorem sθ₂_pos : 0 < sin θ₂ := sin_pos_W θ₂_mem_W

theorem cθ₂_gt : -(1 / 2) < cos θ₂ :=
  cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos, pi_div_two_lt_θ₂']) θ₂_lt_two_pi_div_three

theorem cθ₂_lt : cos θ₂ < -(1 / 3) := by
  have h := θ₂_bounds.1
  have := cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) θ₂_lt_pi'.le h
  rwa [cos_arccos (by norm_num) (by norm_num)] at this

theorem t₂_pos : 0 < ObtuseMono.t₂ := by
  rw [ObtuseMono.t₂_eq_tTwo]; exact tTwo_pos pi_div_two_lt_θ₂' θ₂_lt_pi'

theorem F₂_t₂ : F₂ θ₂ ObtuseMono.t₂ = 0 := by
  rw [ObtuseMono.t₂_eq_tTwo]; exact F₂_tTwo pi_div_two_lt_θ₂' θ₂_lt_pi'

theorem sin_t₂_pos : 0 < sin ObtuseMono.t₂ :=
  sin_pos_of_pos_of_lt_pi t₂_pos (by linarith [t₂_lt_half, θ₂_lt_pi', pi_pos])

/-- `2 s sin t₂ ≤ -c`, from `F₂(θ₂, t₂) = 0`. -/
theorem sin_t₂_le : 2 * sin θ₂ * sin ObtuseMono.t₂ ≤ -cos θ₂ := by
  have h := F₂_t₂
  unfold F₂ bb at h
  have h1 := cos_le_one ObtuseMono.t₂
  have h2 : 0 ≤ 1 / 2 - cos θ₂ := by linarith [cθ₂_lt]
  nlinarith

theorem fI_lam3 {θ t : ℝ} (hs : sin θ ≠ 0) (ht : sin t ≠ 0) :
    fI θ (lam3 θ t) t = tan (θ / 2) := by
  unfold fI lam3
  rw [tan_half_eq hs]
  field_simp
  ring

theorem fI_base : fI θ₂ lam₀ ObtuseMono.t₂ = tan (θ₂ / 2) :=
  fI_lam3 sθ₂_pos.ne' sin_t₂_pos.ne'

theorem gI_base : gI θ₂ lam₀ ObtuseMono.t₂ = tan (θ₂ / 2) + sin θ₂ := by
  have hs := sθ₂_pos.ne'
  have ht := sin_t₂_pos.ne'
  have hF := F₂_t₂
  unfold F₂ bb at hF
  unfold gI lam₀ lam3
  rw [tan_half_eq hs, sin_sub]
  field_simp
  linear_combination (2 * sin θ₂) * hF - sin θ₂ * (sin_sq_add_cos_sq ObtuseMono.t₂) +
    2 * sin ObtuseMono.t₂ * (sin_sq_add_cos_sq θ₂)

theorem tau_θ₂ : tan (θ₂ / 2) * (1 + cos θ₂) = sin θ₂ := tau_mul_one_add_cos sθ₂_pos.ne'

/-- `Γ₂(θ₂) = 0` at the switch `t₂`: `s C₀(h₂) = (1 - d) S₁(h₂)`. -/
theorem Γ_base : sin θ₂ * C₀ θ₂ (θ₂ / 2 - ObtuseMono.t₂) =
    (1 - dd θ₂) * S₁ θ₂ (θ₂ / 2 - ObtuseMono.t₂) := by
  have h := Γ₂_θ₂
  unfold Γ₂ at h
  rw [← ObtuseMono.t₂_eq_tTwo] at h
  linarith

theorem Mreg_base : Mreg bQ = 0 := by
  have h1 := MIreg_zero θ₂ ObtuseMono.t₂ lam₀
  have h2 := MRreg_zero θ₂ ObtuseMono.t₂ lam₀
  rw [gI_base] at h1
  rw [fI_base, sub_self, neg_zero] at h2
  have hs := sθ₂_pos.ne'
  have h1' : MIreg bQ = 0 := by
    rw [bQ, h1]; field_simp; ring
  show (MIreg bQ, MRreg bQ) = 0
  rw [h1', show MRreg bQ = 0 from h2]
  rfl

theorem jq_base : jq bQ = 0 := by
  have h := jq_zero_uv sθ₂_pos.ne' fI_base gI_base
  rw [show bQ = ((θ₂, 0), (ObtuseMono.t₂, lam₀)) from rfl, h, Γ_base, sub_self, mul_zero]

/-! ## The arm `Y` at the base point -/

theorem gII_base : gII θ₂ ObtuseMono.t₂ lam₀ ObtuseMono.t₂ = tan (θ₂ / 2) + sin θ₂ := by
  rw [gII_self, gI_base]

theorem fMid_base : fMid θ₂ ObtuseMono.t₂ lam₀ ObtuseMono.t₂ = tan (θ₂ / 2) := by
  rw [fMid_self, fI_base]

theorem Yg_base : Yg θ₂ ObtuseMono.t₂ lam₀ ObtuseMono.t₂ = 0 := by
  unfold Yg; rw [gII_base]; field_simp [sθ₂_pos.ne']; ring

theorem continuous_Yg (θ φ lam : ℝ) : Continuous (Yg θ φ lam) := by
  unfold Yg; have := continuous_gII θ φ lam; fun_prop

/-- `Y'(t₂) = -e/s`, `e = 1/2 + c`. -/
theorem hasDerivAt_Yg_base :
    HasDerivAt (Yg θ₂ ObtuseMono.t₂ lam₀) (-(cos θ₂ + 1 / 2) / sin θ₂) ObtuseMono.t₂ := by
  have h := (((hasDerivAt_gII θ₂ ObtuseMono.t₂ lam₀ ObtuseMono.t₂).sub_const (tan (θ₂ / 2))).div_const
    (sin θ₂)).sub_const 1
  unfold Yg
  refine h.congr_deriv ?_
  rw [gII_base, fMid_base]
  have hs := sθ₂_pos.ne'
  have hτ := tau_θ₂
  field_simp
  linear_combination (-(2 : ℝ)) * hτ

theorem hasDerivAt_fMid_base :
    HasDerivAt (fun L => fMid θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + L)) 1 0 := by
  have h := (hasDerivAt_fMid θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add ObtuseMono.t₂)
  refine h.congr_deriv ?_
  rw [add_zero, fMid_base]
  have hs := sθ₂_pos.ne'
  have hτ := tau_θ₂
  field_simp
  linear_combination hτ

theorem hasDerivAt_gII_base :
    HasDerivAt (fun L => gII θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + L)) (-(cos θ₂ + 1 / 2)) 0 := by
  have h := (hasDerivAt_gII θ₂ ObtuseMono.t₂ lam₀ (ObtuseMono.t₂ + 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add ObtuseMono.t₂)
  refine h.congr_deriv ?_
  rw [add_zero, gII_base, fMid_base]
  have hs := sθ₂_pos.ne'
  have hτ := tau_θ₂
  field_simp
  linear_combination (-(2 : ℝ)) * hτ

/-! ## The derivative of `I / L²` in the length -/

theorem differentiableAt_bQ {F : Q → ℝ} (hF : ContDiffOn ℝ 1 F UQ) : DifferentiableAt ℝ F bQ :=
  (hF.contDiffAt (isOpen_UQ.mem_nhds bQ_mem)).differentiableAt (by norm_num)

theorem hasDerivAt_curveL :
    HasDerivAt (fun L : ℝ => (((θ₂, L), (ObtuseMono.t₂, lam₀)) : Q)) ((0, 1), (0, 0)) 0 :=
  ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)).prodMk (hasDerivAt_const _ _)

theorem momentIO_line (L : ℝ) :
    momentIO θ₂ ObtuseMono.t₂ (θ₂ - ObtuseMono.t₂ - L) lam₀ =
      ∫ t in ObtuseMono.t₂..ObtuseMono.t₂ + L,
        Yg θ₂ ObtuseMono.t₂ lam₀ t * sin (t - ObtuseMono.t₂) := by
  unfold momentIO Yg
  rw [show θ₂ - (θ₂ - ObtuseMono.t₂ - L) = ObtuseMono.t₂ + L by ring]

theorem MIreg_lineL :
    HasDerivAt (fun L => MIreg ((θ₂, L), (ObtuseMono.t₂, lam₀)))
      (-(cos θ₂ + 1 / 2) / (3 * sin θ₂)) 0 := by
  set g := fun L => MIreg ((θ₂, L), (ObtuseMono.t₂, lam₀)) with hg_def
  have hdiff : DifferentiableAt ℝ g 0 :=
    DifferentiableAt.comp (g := MIreg) (0 : ℝ) (differentiableAt_bQ cd_MIreg)
      hasDerivAt_curveL.differentiableAt
  have hD := hdiff.hasDerivAt
  have hg0 : g 0 = 0 := by
    have := congrArg Prod.fst Mreg_base
    exact this
  set F := fun L => momentIO θ₂ ObtuseMono.t₂ (θ₂ - ObtuseMono.t₂ - L) lam₀ with hF_def
  have hFg : ∀ L, F L = L ^ 2 * g L := fun L => momentIO_eq _ _ _ _
  set Y := Yg θ₂ ObtuseMono.t₂ lam₀
  have hYc := continuous_Yg θ₂ ObtuseMono.t₂ lam₀
  -- l'Hôpital
  have hff' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (Y (ObtuseMono.t₂ + x) * sin x) x := by
    intro x _
    have hc : Continuous fun t => Y t * sin (t - ObtuseMono.t₂) := by fun_prop
    have h1 := (hc.integral_hasStrictDerivAt ObtuseMono.t₂ (ObtuseMono.t₂ + x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_add ObtuseMono.t₂)
    have e : F = fun L => ∫ t in ObtuseMono.t₂..ObtuseMono.t₂ + L,
        Y t * sin (t - ObtuseMono.t₂) := funext momentIO_line
    rw [e]
    refine h1.congr_deriv ?_
    simp only [add_sub_cancel_left, mul_one]
  have hgg' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    intro x _
    simpa using hasDerivAt_pow 3 x
  have hg' : ∀ x ∈ Ioo (0 : ℝ) 1, 3 * x ^ 2 ≠ 0 := fun x hx => by
    have := hx.1; positivity
  have hfa : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun L => L ^ 2 * g L) (𝓝 0) (𝓝 (0 ^ 2 * g 0)) :=
      ((continuous_pow 2).tendsto 0).mul hdiff.continuousAt.tendsto
    rw [hg0, mul_zero] at h1
    have : F = fun L => L ^ 2 * g L := funext hFg
    rw [this]
    exact h1.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ => x ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 3).tendsto (0 : ℝ))
    rw [zero_pow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hY := hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_Yg_base
  have hS := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_sin (0 : ℝ))
  have hdiv : Tendsto (fun x => Y (ObtuseMono.t₂ + x) * sin x / (3 * x ^ 2)) (𝓝[>] 0)
      (𝓝 (-(cos θ₂ + 1 / 2) / (3 * sin θ₂))) := by
    have hprod := ((hY.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => hx.ne'))).mul
      (hS.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => hx.ne')))).const_mul (1 / 3)
    rw [cos_zero, mul_one] at hprod
    convert! hprod.congr' ?_ using 2
    · field_simp
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := ne_of_gt hx
      simp only [smul_eq_mul, zero_add, sin_zero, sub_zero, Yg_base]
      field_simp
      ring
  have hL := HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1) hff' hgg' hg' hfa
    hga hdiv
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hD).mono_left
    (nhdsWithin_mono _ (fun x (hx : (0 : ℝ) < x) => hx.ne'))
  have heq : (fun x => F x / x ^ 3) =ᶠ[𝓝[>] 0] fun t => t⁻¹ • (g (0 + t) - g 0) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    rw [hFg, hg0, zero_add, sub_zero, smul_eq_mul]
    field_simp
  have := tendsto_nhds_unique (hL.congr' heq) hsl
  rw [← this] at hD
  exact hD

end AngledSofa.ObtuseFive
