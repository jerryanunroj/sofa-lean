import SofaProof.Obtuse.PatternI.S1957Wall

/-!
# Proposition 19.5.7 (two-time wall inequality) from Lemma 19.5.8

We combine the Duhamel formulas of `S1957Wall`, the refined law (K2) and Lemma 19.5.6
(`arms_reinforced`). The kernel comparison of **Lemma 19.5.8** is isolated as the named Prop
`Kernel1958 θ` (proved in `S1957Kern`). With `h = t − r`, `E(x) = e^{−λ(h−x)}`, the proof of
Proposition 19.5.7 gives

`−A_{q(t)}(r) ≥ ∫₀ʰ [sin h · E · min(1, G(r + x)) − (sin x − sin h · E)⁺] dx`,

and the same with `F(t − x)` for `−B_{q(r)}(t)` (reflection and time reversal).

## Main statements

* `pw_law`: the pointwise bound `GE + (1 − ρ_α)(E − B) ≥ min(1, G) E − (B − E)⁺` under (K2).
* `wallA_bound`, `wallB_bound`: the integral lower bounds for `−A` and `−B`.
* `prop1957_of`: **Proposition 19.5.7** from `Kernel1958 θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.S1957

open Real Set MeasureTheory Filter Topology Sofa AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace Interval

variable {θ : ℝ} {K : Set ℝ²}

/-- **Lemma 19.5.8** (comparison of the wall and arm integrals), in the variable `x = hy`:
for `0 < h ≤ H` and a continuous `Γ` with the reinforced lower bounds (19.13) of Lemma 19.5.6
for every comparison arm `W = σZ`, `∫₀ʰ (sin x − sin h · e^{−λ(h−x)})⁺ dx <
sin h ∫₀ʰ e^{−λ(h−x)} min(1, Γ(x)) dx`. -/
def Kernel1958 (θ : ℝ) : Prop :=
  ∀ H h : ℝ, HFacts1955 θ H → 0 < h → h ≤ H → ∀ Γ : ℝ → ℝ, ContinuousOn Γ (Icc 0 h) →
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → Wsig σ (sin θ) (-cos θ) h ≤ 2 / 3 → ∀ x ∈ Icc 0 h,
      Wsig σ (sin θ) (-cos θ) (h - x) / (1 - Wsig σ (sin θ) (-cos θ) h / 2) ≤ Γ x) →
    ∫ x in (0 : ℝ)..h, max (sin x - sin h * exp (-lam θ * (h - x))) 0 <
      ∫ x in (0 : ℝ)..h, sin h * exp (-lam θ * (h - x)) * min 1 (Γ x)

/-! ## The refined law, pointwise -/

lemma lawPlus_of_nonneg {G : ℝ} (hG : 0 ≤ G) : lawPlus G = max G ((1 + G) / 2) := by
  unfold lawPlus; rw [max_eq_left hG]

/-- Under the refined law `ρ ≤ Λ⁺(G)` with `G ≥ 0`: `1 + G − ρ ≥ (1 + min(1, G))/2`. -/
lemma law_arm {G ρ : ℝ} (hG : 0 ≤ G) (hρ : ρ ≤ lawPlus G) : (1 + min 1 G) / 2 ≤ 1 + G - ρ := by
  rw [lawPlus_of_nonneg hG] at hρ
  rcases le_total G 1 with h1 | h1
  · rw [min_eq_right h1]
    have : ρ ≤ (1 + G) / 2 := by
      rcases le_total G ((1 + G) / 2) with h2 | h2
      · rwa [max_eq_right h2] at hρ
      · rw [max_eq_left h2] at hρ; linarith
    linarith
  · rw [min_eq_left h1]
    have : ρ ≤ G := by
      rcases le_total G ((1 + G) / 2) with h2 | h2
      · rw [max_eq_right h2] at hρ; linarith
      · rwa [max_eq_left h2] at hρ
    linarith

/-- The pointwise bound of the proof of Proposition 19.5.7: with `a = sin h · E ≥ 0`,
`b = sin x ≥ 0`, `G ≥ 0` and `0 ≤ ρ ≤ Λ⁺(G)`,
`a(1 + G − ρ) − (1 − ρ) b ≥ a min(1, G) − (b − a)⁺`. -/
lemma pw_law {a b G ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ lawPlus G) : a * min 1 G - max (b - a) 0 ≤ a * (1 + G - ρ) - (1 - ρ) * b := by
  have hm1 : min 1 G ≤ 1 := min_le_left _ _
  have hmG : min 1 G ≤ G := min_le_right _ _
  have hmx : b - a ≤ max (b - a) 0 := le_max_left _ _
  have hmx0 : 0 ≤ max (b - a) 0 := le_max_right _ _
  rcases le_total ρ 1 with h1 | h1
  · nlinarith [mul_le_mul_of_nonneg_left hmG ha, mul_le_mul_of_nonneg_left hmx (by linarith : 0 ≤ 1 - ρ)]
  · have hG1 : 1 ≤ G := by
      by_contra h
      push Not at h
      rw [lawPlus_of_nonneg hG, max_eq_right (by linarith)] at hρ
      linarith
    have hρG : ρ ≤ G := by
      rw [lawPlus_of_nonneg hG, max_eq_left (by linarith)] at hρ; exact hρ
    nlinarith [mul_le_mul_of_nonneg_left hm1 ha, mul_nonneg ha (by linarith : 0 ≤ G - ρ),
      mul_nonneg (by linarith : 0 ≤ ρ - 1) hb]

lemma rhoAl_nonneg (θ : ℝ) (K : Set ℝ²) (x : ℝ) : 0 ≤ rhoAl θ K x := ENNReal.toReal_nonneg

lemma rhoBe_nonneg (K : Set ℝ²) (x : ℝ) : 0 ≤ rhoBe K x := ENNReal.toReal_nonneg

/-- (K2) where both arms are nonnegative: `ρ_α ≤ Λ⁺(G)` a.e. -/
lemma ae_law_al (hK : IsStructuredMax θ K) {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ θ)
    (hnn : ∀ x ∈ Icc r t, 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x) :
    ∀ᵐ x, x ∈ Icc r t → rhoAl θ K x ≤ lawPlus (armG θ K x) := by
  filter_upwards [hK.law_al] with x hx hxI
  have hx0 : x ∈ Icc 0 θ := ⟨hr.trans hxI.1, hxI.2.trans ht⟩
  obtain ⟨-, h2, h3⟩ := hx hx0
  obtain ⟨hF, hG⟩ := hnn x hxI
  rcases hF.lt_or_eq with hF | hF
  · exact h2 hF
  · have := h3 hF.symm; linarith

/-- (K2) where both arms are nonnegative: `ρ_β ≤ Λ⁺(F)` a.e. -/
lemma ae_law_be (hK : IsStructuredMax θ K) {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ θ)
    (hnn : ∀ x ∈ Icc r t, 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x) :
    ∀ᵐ x, x ∈ Icc r t → rhoBe K x ≤ lawPlus (armF θ K x) := by
  filter_upwards [hK.law_be] with x hx hxI
  have hx0 : x ∈ Icc 0 θ := ⟨hr.trans hxI.1, hxI.2.trans ht⟩
  obtain ⟨-, h2, h3⟩ := hx hx0
  obtain ⟨hF, hG⟩ := hnn x hxI
  rcases hG.lt_or_eq with hG | hG
  · exact h2 hG
  · have := h3 hG.symm; linarith

/-! ## The integral bounds for the walls -/

lemma rhoAl_int (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) : IntervalIntegrable (rhoAl θ K) volume r t := by
  obtain ⟨-, -, hρa, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  exact hρa.mono_set (by rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht)

lemma rhoBe_int (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) : IntervalIntegrable (rhoBe K) volume r t := by
  obtain ⟨-, -, -, hρb, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  exact hρb.mono_set (by rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht)

/-- The lower bound for `−A_{q(t)}(r)` in the proof of **Proposition 19.5.7**. -/
theorem wallA_bound (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ)
    (hnn : ∀ x ∈ Icc r t, 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x)
    (hsin : ∀ x ∈ Icc 0 (t - r), 0 ≤ sin x) :
    ∫ x in (0 : ℝ)..(t - r), (sin (t - r) * exp (-lam θ * ((t - r) - x)) *
        min 1 (armG θ K (r + x)) -
        max (sin x - sin (t - r) * exp (-lam θ * ((t - r) - x))) 0) ≤
      -wallAz θ K (innerC θ K t) r := by
  have hR := hK.regular
  obtain ⟨hFc, hGc, -, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hR
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hsub : Icc r t ⊆ Icc 0 θ := Icc_subset_Icc hr ht
  have hS : 0 ≤ sin (t - r) := hsin (t - r) ⟨by linarith, le_rfl⟩
  have e1 := duhamelA hθ1 hθπ hR hr hrt ht
  have e2 := expF hθ1 hθπ hR hr hrt ht
  have hFr : 0 ≤ exp (-lam θ * (t - r)) * (sin θ * armF θ K r) :=
    mul_nonneg (exp_pos _).le (mul_nonneg hs.le (hnn r ⟨le_rfl, hrt⟩).1)
  have hρi := rhoAl_int hθ1 hθπ hR hr hrt ht
  have hGi : IntervalIntegrable (fun τ => 1 + armG θ K τ - rhoAl θ K τ) volume r t :=
    ((continuousOn_const.add (hGc.mono hsub)).intervalIntegrable_of_Icc hrt).sub hρi
  have hi1 : IntervalIntegrable
      (fun τ => exp (-lam θ * (t - τ)) * (1 + armG θ K τ - rhoAl θ K τ)) volume r t :=
    hGi.continuousOn_mul (by fun_prop)
  have hi2 : IntervalIntegrable (fun τ => (1 - rhoAl θ K τ) * sin (τ - r)) volume r t :=
    ((intervalIntegrable_const).sub hρi).mul_continuousOn (by fun_prop)
  have hcont : ContinuousOn (fun τ => sin (t - r) * exp (-lam θ * (t - τ)) * min 1 (armG θ K τ) -
      max (sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ))) 0) (Icc r t) := by
    have hm : ContinuousOn (fun τ => min 1 (armG θ K τ)) (Icc r t) :=
      (continuous_const.min continuous_id).comp_continuousOn (hGc.mono hsub)
    have h1 : ContinuousOn (fun τ => sin (t - r) * exp (-lam θ * (t - τ))) (Icc r t) := by
      fun_prop
    have h2 : ContinuousOn (fun τ => sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ)))
        (Icc r t) := by fun_prop
    exact (h1.mul hm).sub ((continuous_id.max continuous_const).comp_continuousOn h2)
  -- the integral over `[r, t]`
  have key : ∫ τ in r..t, (sin (t - r) * exp (-lam θ * (t - τ)) * min 1 (armG θ K τ) -
      max (sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ))) 0) ≤
      -wallAz θ K (innerC θ K t) r := by
    have hmono : ∫ τ in r..t, (sin (t - r) * exp (-lam θ * (t - τ)) * min 1 (armG θ K τ) -
        max (sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ))) 0) ≤
        ∫ τ in r..t, (sin (t - r) * (exp (-lam θ * (t - τ)) * (1 + armG θ K τ - rhoAl θ K τ)) -
          (1 - rhoAl θ K τ) * sin (τ - r)) := by
      refine intervalIntegral.integral_mono_ae_restrict hrt (hcont.intervalIntegrable_of_Icc hrt)
        ((hi1.const_mul _).sub hi2) ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [ae_law_al hK hr ht hnn] with τ hτ hτI
      have ha : 0 ≤ sin (t - r) * exp (-lam θ * (t - τ)) := mul_nonneg hS (exp_pos _).le
      have hb : 0 ≤ sin (τ - r) := hsin (τ - r) ⟨by linarith [hτI.1], by linarith [hτI.2]⟩
      have := pw_law ha hb (hnn τ hτI).2 (rhoAl_nonneg θ K τ) (hτ hτI)
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul]
      at hmono
    have : sin (t - r) * (∫ τ in r..t, exp (-lam θ * (t - τ)) * (1 + armG θ K τ - rhoAl θ K τ)) ≤
        sin (t - r) * (sin θ * armF θ K t) :=
      mul_le_mul_of_nonneg_left (by linarith) hS
    linarith
  have hsubst : (∫ x in (0 : ℝ)..(t - r), (fun τ => sin (t - r) * exp (-lam θ * (t - τ)) *
      min 1 (armG θ K τ) - max (sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ))) 0) (r + x)) =
      ∫ τ in r..t, (sin (t - r) * exp (-lam θ * (t - τ)) * min 1 (armG θ K τ) -
        max (sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ))) 0) := by
    rw [intervalIntegral.integral_comp_add_left (fun τ => sin (t - r) * exp (-lam θ * (t - τ)) *
      min 1 (armG θ K τ) - max (sin (τ - r) - sin (t - r) * exp (-lam θ * (t - τ))) 0) r,
      add_zero, add_sub_cancel]
  rw [← hsubst] at key
  refine le_trans (le_of_eq ?_) key
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  rw [show t - (r + x) = t - r - x by ring, show r + x - r = x by ring]

/-- The lower bound for `−B_{q(r)}(t)` in the proof of **Proposition 19.5.7**. -/
theorem wallB_bound (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ)
    (hnn : ∀ x ∈ Icc r t, 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x)
    (hsin : ∀ x ∈ Icc 0 (t - r), 0 ≤ sin x) :
    ∫ x in (0 : ℝ)..(t - r), (sin (t - r) * exp (-lam θ * ((t - r) - x)) *
        min 1 (armF θ K (t - x)) -
        max (sin x - sin (t - r) * exp (-lam θ * ((t - r) - x))) 0) ≤
      -wallBz θ K (innerC θ K r) t := by
  have hR := hK.regular
  obtain ⟨hFc, hGc, -, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hR
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hsub : Icc r t ⊆ Icc 0 θ := Icc_subset_Icc hr ht
  have hS : 0 ≤ sin (t - r) := hsin (t - r) ⟨by linarith, le_rfl⟩
  have e1 := duhamelB hθ1 hθπ hR hr hrt ht
  have e2 := expG hθ1 hθπ hR hr hrt ht
  have hGt : 0 ≤ exp (-lam θ * (t - r)) * (sin θ * armG θ K t) :=
    mul_nonneg (exp_pos _).le (mul_nonneg hs.le (hnn t ⟨hrt, le_rfl⟩).2)
  have hρi := rhoBe_int hθ1 hθπ hR hr hrt ht
  have hFi : IntervalIntegrable (fun τ => 1 + armF θ K τ - rhoBe K τ) volume r t :=
    ((continuousOn_const.add (hFc.mono hsub)).intervalIntegrable_of_Icc hrt).sub hρi
  have hi1 : IntervalIntegrable
      (fun τ => exp (-lam θ * (τ - r)) * (1 + armF θ K τ - rhoBe K τ)) volume r t :=
    hFi.continuousOn_mul (by fun_prop)
  have hi2 : IntervalIntegrable (fun τ => (1 - rhoBe K τ) * sin (t - τ)) volume r t :=
    ((intervalIntegrable_const).sub hρi).mul_continuousOn (by fun_prop)
  have hcont : ContinuousOn (fun τ => sin (t - r) * exp (-lam θ * (τ - r)) * min 1 (armF θ K τ) -
      max (sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r))) 0) (Icc r t) := by
    have hm : ContinuousOn (fun τ => min 1 (armF θ K τ)) (Icc r t) :=
      (continuous_const.min continuous_id).comp_continuousOn (hFc.mono hsub)
    have h1 : ContinuousOn (fun τ => sin (t - r) * exp (-lam θ * (τ - r))) (Icc r t) := by
      fun_prop
    have h2 : ContinuousOn (fun τ => sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r)))
        (Icc r t) := by fun_prop
    exact (h1.mul hm).sub ((continuous_id.max continuous_const).comp_continuousOn h2)
  have key : ∫ τ in r..t, (sin (t - r) * exp (-lam θ * (τ - r)) * min 1 (armF θ K τ) -
      max (sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r))) 0) ≤
      -wallBz θ K (innerC θ K r) t := by
    have hmono : ∫ τ in r..t, (sin (t - r) * exp (-lam θ * (τ - r)) * min 1 (armF θ K τ) -
        max (sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r))) 0) ≤
        ∫ τ in r..t, (sin (t - r) * (exp (-lam θ * (τ - r)) * (1 + armF θ K τ - rhoBe K τ)) -
          (1 - rhoBe K τ) * sin (t - τ)) := by
      refine intervalIntegral.integral_mono_ae_restrict hrt (hcont.intervalIntegrable_of_Icc hrt)
        ((hi1.const_mul _).sub hi2) ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [ae_law_be hK hr ht hnn] with τ hτ hτI
      have ha : 0 ≤ sin (t - r) * exp (-lam θ * (τ - r)) := mul_nonneg hS (exp_pos _).le
      have hb : 0 ≤ sin (t - τ) := hsin (t - τ) ⟨by linarith [hτI.2], by linarith [hτI.1]⟩
      have := pw_law ha hb (hnn τ hτI).1 (rhoBe_nonneg K τ) (hτ hτI)
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul]
      at hmono
    have : sin (t - r) * (∫ τ in r..t, exp (-lam θ * (τ - r)) * (1 + armF θ K τ - rhoBe K τ)) ≤
        sin (t - r) * (sin θ * armG θ K r) :=
      mul_le_mul_of_nonneg_left (by linarith) hS
    linarith
  have hsubst : (∫ x in (0 : ℝ)..(t - r), (fun τ => sin (t - r) * exp (-lam θ * (τ - r)) *
      min 1 (armF θ K τ) - max (sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r))) 0) (t - x)) =
      ∫ τ in r..t, (sin (t - r) * exp (-lam θ * (τ - r)) * min 1 (armF θ K τ) -
        max (sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r))) 0) := by
    rw [intervalIntegral.integral_comp_sub_left (fun τ => sin (t - r) * exp (-lam θ * (τ - r)) *
      min 1 (armF θ K τ) - max (sin (t - τ) - sin (t - r) * exp (-lam θ * (τ - r))) 0) t,
      sub_zero, sub_sub_cancel]
  rw [← hsubst] at key
  refine le_trans (le_of_eq ?_) key
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  rw [show t - x - r = t - r - x by ring, show t - (t - x) = x by ring]


/-! ## Proposition 19.5.7 -/

/-- The hypotheses (19.12) of Lemma 19.5.6 hold on `[r, t]` where both arms are nonnegative:
"(19.5) gives `sF' + uF = 1 + G − ρ_α ≥ 1 + G − Λ⁺(G) = (1 + min(1, G))/2` almost everywhere,
and reflection gives the other inequality." -/
theorem armHyp_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsStructuredMax θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ)
    (hnn : ∀ x ∈ Icc r t, 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ArmHyp (armF θ K) (armG θ K) r (t - r) (sin θ) (-cos θ) σ := by
  have hR := hK.regular
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [pi_pos])
  have e : r + (t - r) = t := by ring
  have hsub : uIcc r (r + (t - r)) ⊆ uIcc 0 θ := by
    rw [e, uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht
  obtain ⟨acF, dF⟩ := kinF hθ1 hθπ hR
  obtain ⟨acG, dG⟩ := kinG hθ1 hθπ hR
  refine ⟨hs, by linarith, by linarith, hσ0, hσ1, acF.mono hsub, acG.mono hsub,
    fun x hx => hnn x (e ▸ hx), ?_, ?_⟩
  · filter_upwards [dF, ae_law_al hK hr ht hnn] with x hx hl hxI
    rw [e] at hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hxI' : x ∈ Icc r t := Ioo_subset_Icc_self hxI
    rw [(hx hx0).deriv]
    have h1 := law_arm (hnn x hxI').2 (hl hxI')
    unfold fF
    rw [mul_div_cancel₀ _ hs.ne']
    linarith
  · filter_upwards [dG, ae_law_be hK hr ht hnn] with x hx hl hxI
    rw [e] at hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hxI' : x ∈ Icc r t := Ioo_subset_Icc_self hxI
    rw [(hx hx0).deriv]
    have h1 := law_arm (hnn x hxI').1 (hl hxI')
    unfold fG
    rw [mul_div_cancel₀ _ hs.ne']
    linarith

/-- **Proposition 19.5.7** (two-time wall inequality) from Lemma 19.5.8 (`Kernel1958 θ`). -/
theorem prop1957_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (hk : Kernel1958 θ) : Prop1957 θ := by
  intro H hH K hK r t hr hrt ht hH' hnn
  have hR := hK.regular
  obtain ⟨hFc, hGc, -, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hR
  have hHπ : H ≤ π := by
    have h1 := hH.2.1
    have h2 : min ((|cos θ| / sin θ) ^ 2) (θ - π / 2) ≤ θ - π / 2 := min_le_right _ _
    linarith
  have hsin : ∀ x ∈ Icc 0 (t - r), 0 ≤ sin x := fun x hx =>
    sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have h0 : 0 < t - r := by linarith
  have hsub : Icc r t ⊆ Icc 0 θ := Icc_subset_Icc hr ht
  -- continuity of the integrands
  have hcg : Continuous fun x : ℝ =>
      max (sin x - sin (t - r) * exp (-lam θ * ((t - r) - x))) 0 := by fun_prop
  have hpos : ∀ Γ : ℝ → ℝ, ContinuousOn Γ (Icc 0 (t - r)) →
      ∫ x in (0 : ℝ)..(t - r), max (sin x - sin (t - r) * exp (-lam θ * ((t - r) - x))) 0 <
        ∫ x in (0 : ℝ)..(t - r), sin (t - r) * exp (-lam θ * ((t - r) - x)) * min 1 (Γ x) →
      0 < ∫ x in (0 : ℝ)..(t - r), (sin (t - r) * exp (-lam θ * ((t - r) - x)) * min 1 (Γ x) -
        max (sin x - sin (t - r) * exp (-lam θ * ((t - r) - x))) 0) := by
    intro Γ hΓ hlt
    have hm : ContinuousOn (fun x => min 1 (Γ x)) (Icc 0 (t - r)) :=
      (continuous_const.min continuous_id).comp_continuousOn hΓ
    have hf : ContinuousOn (fun x => sin (t - r) * exp (-lam θ * ((t - r) - x)) * min 1 (Γ x))
        (Icc 0 (t - r)) := (Continuous.continuousOn (by fun_prop)).mul hm
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc h0.le)
      (hcg.intervalIntegrable _ _)]
    linarith
  constructor
  · -- the wall `A`
    have hΓc : ContinuousOn (fun x => armG θ K (r + x)) (Icc 0 (t - r)) :=
      hGc.comp (Continuous.continuousOn (by fun_prop))
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hΓ : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → Wsig σ (sin θ) (-cos θ) (t - r) ≤ 2 / 3 →
        ∀ x ∈ Icc 0 (t - r), Wsig σ (sin θ) (-cos θ) ((t - r) - x) /
          (1 - Wsig σ (sin θ) (-cos θ) (t - r) / 2) ≤ armG θ K (r + x) := by
      intro σ hσ0 hσ1 hw x hx
      have hA := armHyp_of hθ1 hθπ hK hr hrt.le ht hnn hσ0 hσ1
      have h1 := (arms_reinforced hA hw x hx).1
      have hW1 : 0 ≤ Wsig σ (sin θ) (-cos θ) ((t - r) - x) :=
        wsig_nonneg hσ0 hA.hs hA.hu (by linarith [hx.2])
      have hW2 : 0 ≤ Wsig σ (sin θ) (-cos θ) x := wsig_nonneg hσ0 hA.hs hA.hu hx.1
      have hd : 0 < 1 - Wsig σ (sin θ) (-cos θ) (t - r) / 2 := by linarith
      refine le_trans ?_ h1
      exact le_mul_of_one_le_right (div_nonneg hW1 hd.le) (by linarith)
    have hlt := hpos _ hΓc (hk H (t - r) hH h0 hH' _ hΓc hΓ)
    have hb := wallA_bound hθ1 hθπ hK hr hrt.le ht hnn hsin
    linarith
  · -- the wall `B`
    have hΓc : ContinuousOn (fun x => armF θ K (t - x)) (Icc 0 (t - r)) :=
      hFc.comp (Continuous.continuousOn (by fun_prop))
        (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have hΓ : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → Wsig σ (sin θ) (-cos θ) (t - r) ≤ 2 / 3 →
        ∀ x ∈ Icc 0 (t - r), Wsig σ (sin θ) (-cos θ) ((t - r) - x) /
          (1 - Wsig σ (sin θ) (-cos θ) (t - r) / 2) ≤ armF θ K (t - x) := by
      intro σ hσ0 hσ1 hw x hx
      have hA := armHyp_of hθ1 hθπ hK hr hrt.le ht hnn hσ0 hσ1
      have h1 := (arms_reinforced hA hw ((t - r) - x)
        ⟨by linarith [hx.2], by linarith [hx.1]⟩).2
      rw [show r + (t - r - x) = t - x by ring] at h1
      have hW1 : 0 ≤ Wsig σ (sin θ) (-cos θ) ((t - r) - x) :=
        wsig_nonneg hσ0 hA.hs hA.hu (by linarith [hx.2])
      have hW2 : 0 ≤ Wsig σ (sin θ) (-cos θ) ((t - r) - ((t - r) - x)) :=
        wsig_nonneg hσ0 hA.hs hA.hu (by linarith [hx.1])
      have hd : 0 < 1 - Wsig σ (sin θ) (-cos θ) (t - r) / 2 := by linarith
      refine le_trans ?_ h1
      exact le_mul_of_one_le_right (div_nonneg hW1 hd.le) (by linarith)
    have hlt := hpos _ hΓc (hk H (t - r) hH h0 hH' _ hΓc hΓ)
    have hb := wallB_bound hθ1 hθπ hK hr hrt.le ht hnn hsin
    linarith

end AngledSofa.Obtuse.PatternI.S1957
