import SofaProof.Paper.Ch16_L1631Phase
import SofaProof.FiveSofa.L1621LemMain
import SofaProof.FiveSofa.L1621Asm
import SofaProof.FiveSofa.L1621Kernel

/-!
# Lemma 16.3.1, the moving cut: the gain at fixed lengths

The first inequality of (16.21), `𝒟̇ > rE max(0, ℓ̇∗)`, at a Gerver match, for every cut
`0 ≤ d ≤ L` (the proof of Lemma 16.3.1 proves it "for both constraints at once"). The setting is
Section 16.2: `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max = θ₂/2`, `0 ≤ d ≤ L`, `a = −cos θ`, `s = sin θ`,
`κ = a/s`, `E = e^{-κd}`, `r = 1/s`. At a match `w = V = X(d)`. Everything is in `θ`-units:
`𝒟_θ = V_θ − ∂_θ X(d)` at fixed `(L, d)` and `ℓ = 1 − 2Φ_θ` (the paper's dot is `∂_k = s² ∂_θ`).

* `chord_pw`, `chord_match`: at a match the reflected arm is concave (`z` is nondecreasing,
  including the upward jump at the cut since `X(d) = V < 1`), so it lies above its chord.
* `one_sub_aX`: `1 − a X(x) = (1 − a u) e^{-κx}`.
* `init_response_cut`: `−s v̇ > (1 − a)/4` for `L > 2/3` ("Both ends of the reflected arm").
* `final_response_cut`: (16.22) `s² V̇ ≥ m_L (w − a + (v − w)/4)` at a match.
* `gain_match`: `ṗ < 0`, the initial response, and the final comparison
  `𝒟_θ + rE ṗ > rE max(0, y/(1 + y))`, `y = (v − 1)/2` ("The two arms move apart").
* `gain_theta`: `𝒟_θ > rE max(0, ℓ)`, combining `gain_match` with (16.23) (`phase_theta`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1631G

open Real Set Filter Topology intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622 AngledSofa.Paper.L1621G
  AngledSofa.Paper.L1621Cut

/-! ## The chord of the reflected arm -/

theorem mono_of_deriv_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Icc a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hc.continuousOn
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Icc] at ht; rw [(hf t).deriv]; exact h t ⟨ht.1.le, ht.2.le⟩

theorem le_of_deriv_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc a b, 0 ≤ f' t) : f a ≤ f b :=
  mono_of_deriv_Icc hf h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem pw_le' {d : ℝ} {Y₁ Y₂ : ℝ → ℝ} {x : ℝ} (hx : x ≤ d) : pw d Y₁ Y₂ x = Y₁ x := by
  simp [pw, hx]

theorem pw_ge' {d : ℝ} {Y₁ Y₂ : ℝ → ℝ} (hj : Y₁ d = Y₂ d) {x : ℝ} (hx : d ≤ x) :
    pw d Y₁ Y₂ x = Y₂ x := by
  rcases eq_or_lt_of_le hx with e | e
  · rw [← e]; simp [pw, hj]
  · simp [pw, not_le.mpr e]

/-- **A piecewise concave arm lies above its chord** (proof of Lemma 16.3.1, (16.22)): if
`Y₁' = −g₁`, `Y₂' = −g₂`, `g₁` increases on `[0, d]`, `g₂` on `[d, L]`, and the slope jumps down
at the cut (`g₁(d) ≤ g₂(d)`), then the glued arm lies above the chord from `(0, Y(0))` to
`(L, Y(L))`. -/
theorem chord_pw {d L : ℝ} (hd0 : 0 ≤ d) (hdL : d ≤ L) (hL : 0 < L) {Y₁ Y₂ g₁ g₂ : ℝ → ℝ}
    (hY₁ : ∀ x, HasDerivAt Y₁ (-g₁ x) x) (hY₂ : ∀ x, HasDerivAt Y₂ (-g₂ x) x)
    (hj : Y₁ d = Y₂ d) (hg₁ : MonotoneOn g₁ (Icc 0 d)) (hg₂ : MonotoneOn g₂ (Icc d L))
    (hg : g₁ d ≤ g₂ d) {x : ℝ} (hx : x ∈ Icc 0 L) :
    pw d Y₁ Y₂ L + (Y₁ 0 - pw d Y₁ Y₂ L) * (1 - x / L) ≤ pw d Y₁ Y₂ x := by
  rw [pw_ge' hj hdL]
  suffices key : ∃ c, Y₁ 0 ≤ pw d Y₁ Y₂ x + c * x ∧ Y₂ L + c * L ≤ pw d Y₁ Y₂ x + c * x by
    obtain ⟨c, h1, h2⟩ := key
    set y := pw d Y₁ Y₂ x
    have e : Y₂ L + (Y₁ 0 - Y₂ L) * (1 - x / L) = (x * Y₂ L + (L - x) * Y₁ 0) / L := by
      field_simp; ring
    rw [e, div_le_iff₀ hL]
    have k1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx.2)
    have k2 := mul_le_mul_of_nonneg_left h2 hx.1
    nlinarith
  have hlin : ∀ (Y g : ℝ → ℝ) (c : ℝ), (∀ x, HasDerivAt Y (-g x) x) →
      ∀ t, HasDerivAt (fun t => Y t + c * t) (-g t + c) t := fun Y g c hY t =>
    ((hY t).add ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have hlin' : ∀ (Y g : ℝ → ℝ) (c : ℝ), (∀ x, HasDerivAt Y (-g x) x) →
      ∀ t, HasDerivAt (fun t => -(Y t + c * t)) (g t - c) t := fun Y g c hY t =>
    (hlin Y g c hY t).neg.congr_deriv (by ring)
  rcases le_total x d with hxd | hxd
  · refine ⟨g₁ x, ?_, ?_⟩
    · rw [pw_le' hxd]
      have := le_of_deriv_Icc hx.1 (hlin Y₁ g₁ (g₁ x) hY₁) fun t ht => by
        have := hg₁ ⟨ht.1, ht.2.trans hxd⟩ ⟨hx.1, hxd⟩ ht.2; linarith
      simpa using this
    · rw [pw_le' hxd]
      have h1 := le_of_deriv_Icc hxd (hlin' Y₁ g₁ (g₁ x) hY₁) fun t ht => by
        have := hg₁ ⟨hx.1, hxd⟩ ⟨hx.1.trans ht.1, ht.2⟩ ht.1; linarith
      have h2 := le_of_deriv_Icc hdL (hlin' Y₂ g₂ (g₁ x) hY₂) fun t ht => by
        have a1 := hg₂ ⟨le_rfl, hdL⟩ ht ht.1
        have a2 := hg₁ ⟨hx.1, hxd⟩ ⟨hd0, le_rfl⟩ hxd
        linarith
      rw [hj] at h1
      linarith
  · refine ⟨g₂ x, ?_, ?_⟩
    · rw [pw_ge' hj hxd]
      have h1 := le_of_deriv_Icc hd0 (hlin Y₁ g₁ (g₂ x) hY₁) fun t ht => by
        have a1 := hg₁ ht ⟨hd0, le_rfl⟩ ht.2
        have a2 := hg₂ ⟨le_rfl, hdL⟩ ⟨hxd, hx.2⟩ hxd
        linarith
      have h2 := le_of_deriv_Icc hxd (hlin Y₂ g₂ (g₂ x) hY₂) fun t ht => by
        have := hg₂ ⟨ht.1, ht.2.trans hx.2⟩ ⟨hxd, hx.2⟩ ht.2; linarith
      rw [hj] at h1
      linarith
    · rw [pw_ge' hj hxd]
      have := le_of_deriv_Icc hx.2 (hlin' Y₂ g₂ (g₂ x) hY₂) fun t ht => by
        have := hg₂ ⟨hxd, hx.2⟩ ⟨hxd.trans ht.1, ht.2⟩ ht.1; linarith
      linarith

/-- **`1 − a X(x) = (1 − a u) e^{-κx}`** for the first arm `s X' = 1 − a X`, `X(0) = u`. -/
theorem one_sub_aX {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂)
    (x : ℝ) : 1 - a * X x = (1 - a * u) * exp (-(a / s) * x) := by
  have hs := h.s_pos.ne'
  have hd : ∀ t, HasDerivAt (fun t => exp (a / s * t) * (1 - a * X t)) 0 t := fun t => by
    have h1 : HasDerivAt (fun t => exp (a / s * t)) (exp (a / s * t) * (a / s * 1)) t :=
      ((hasDerivAt_id' t).const_mul (a / s)).exp
    refine (h1.mul (((h.hX t).const_mul a).const_sub 1)).congr_deriv ?_
    field_simp; ring
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
  simp only [mul_zero, exp_zero, one_mul, h.X_zero] at this
  have he : exp (-(a / s) * x) * exp (a / s * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  calc 1 - a * X x = exp (-(a / s) * x) * (exp (a / s * x) * (1 - a * X x)) := by
        rw [← mul_assoc, he, one_mul]
    _ = _ := by rw [this]; ring

/-- **At a match the reflected arm lies above its chord** (proof of Lemma 16.3.1, (16.22)): if
`X(d) ≤ 1`, then `z = −Y'` is nondecreasing on `[0, L]`, with an upward jump `(1 − X(d))/(2s)` at
the cut, so `Y(x) ≥ V + (v − V)(1 − x/L)`. -/
theorem chord_match {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂)
    (hXd : X d ≤ 1) {x : ℝ} (hx : x ∈ Icc 0 L) :
    pw d Y₁ Y₂ L + (Y₁ 0 - pw d Y₁ Y₂ L) * (1 - x / L) ≤ pw d Y₁ Y₂ x := by
  have hs := h.s_pos
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  set κ := a / s with hκdef
  have hκ : 0 ≤ κ := div_nonneg ha0 hs.le
  set G₁ : ℝ → ℝ := fun t => ((1 + X t) / 2 - a * Y₁ t) / s with hG₁def
  set G₂ : ℝ → ℝ := fun t => (1 - a * Y₂ t) / s with hG₂def
  have hY₁' : ∀ t, HasDerivAt Y₁ (-G₁ t) t := fun t =>
    (h.hY₁ t).congr_deriv (by simp only [hG₁def]; ring)
  have hY₂' : ∀ t, HasDerivAt Y₂ (-G₂ t) t := fun t =>
    (h.hY₂ t).congr_deriv (by simp only [hG₂def]; ring)
  have hG₁ : ∀ t, HasDerivAt G₁ (κ * G₁ t + (1 - a * X t) / (2 * s ^ 2)) t := fun t => by
    refine (((((h.hX t).const_add 1).div_const 2).sub ((h.hY₁ t).const_mul a)).div_const
      s).congr_deriv ?_
    simp only [hG₁def, hκdef]; field_simp; ring
  have hG₂ : ∀ t, HasDerivAt G₂ (κ * G₂ t) t := fun t => by
    refine ((((h.hY₂ t).const_mul a).const_sub 1).div_const s).congr_deriv ?_
    simp only [hG₂def, hκdef]; field_simp; ring
  have hu6 := h.u_lt
  have hu0 := h.u_pos
  have hX1 : ∀ t, 0 < 1 - a * X t := fun t => by
    rw [one_sub_aX h]
    have : a * u < 1 := by nlinarith
    exact mul_pos (by linarith) (exp_pos _)
  -- `G₁ > 0` on `[0, ∞)`
  have hG₁0 : 0 < G₁ 0 := by
    have := h.two_av_lt
    simp only [hG₁def, h.X_zero]
    apply div_pos _ hs; linarith
  have hG₁pos : ∀ t, 0 ≤ t → 0 < G₁ t := fun t ht => by
    have hd : ∀ t, HasDerivAt (fun t => exp (-κ * t) * G₁ t)
        (exp (-κ * t) * ((1 - a * X t) / (2 * s ^ 2))) t := fun t => by
      have h1 : HasDerivAt (fun t => exp (-κ * t)) (exp (-κ * t) * (-κ * 1)) t :=
        ((hasDerivAt_id' t).const_mul (-κ)).exp
      exact (h1.mul (hG₁ t)).congr_deriv (by ring)
    have := le_of_deriv_Icc ht hd fun t _ =>
      mul_nonneg (exp_pos _).le (div_nonneg (hX1 t).le (by positivity))
    simp only [mul_zero, exp_zero, one_mul] at this
    have h2 : 0 < exp (-κ * t) * G₁ t := lt_of_lt_of_le hG₁0 this
    exact pos_of_mul_pos_right h2 (exp_pos _).le
  have hG₁mono : MonotoneOn G₁ (Icc 0 d) := mono_of_deriv_Icc hG₁ fun t ht =>
    add_nonneg (mul_nonneg hκ (hG₁pos t ht.1).le) (div_nonneg (hX1 t).le (by positivity))
  have hjump : G₁ d ≤ G₂ d := by
    simp only [hG₁def, hG₂def]
    rw [← h.junction]
    apply div_le_div_of_nonneg_right _ hs.le
    linarith
  have hG₂d : 0 ≤ G₂ d := le_trans (hG₁pos d h.d_nonneg).le hjump
  have hG₂pos : ∀ t, 0 ≤ G₂ t := fun t => by
    have hd : ∀ t, HasDerivAt (fun t => exp (-κ * t) * G₂ t) 0 t := fun t => by
      have h1 : HasDerivAt (fun t => exp (-κ * t)) (exp (-κ * t) * (-κ * 1)) t :=
        ((hasDerivAt_id' t).const_mul (-κ)).exp
      exact (h1.mul (hG₂ t)).congr_deriv (by ring)
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t d
    have : 0 ≤ exp (-κ * t) * G₂ t := by rw [hc]; exact mul_nonneg (exp_pos _).le hG₂d
    exact nonneg_of_mul_nonneg_right this (exp_pos _)
  have hG₂mono : MonotoneOn G₂ (Icc d L) := mono_of_deriv_Icc hG₂ fun t _ =>
    mul_nonneg hκ (hG₂pos t)
  exact chord_pw h.d_nonneg h.d_le h.L_pos hY₁' hY₂' h.junction hG₁mono hG₂mono hjump hx

/-! ## The two responses at a general cut -/

/-- **The initial response at a general cut** (proof of Lemma 16.3.1, "Both ends of the
reflected arm"): `−s v̇ > (1 − a)/4` for `L > 2/3`. The variation `y = (y₁, y₂)` solves
`y₁' = κ y₁ + (R − e^{-κx} ṗ/2)/s²` with `R ≥ Y₁ − a`, `y₂' = κ y₂ + (Y₂ − a)/s²`, its sine
moment vanishes, and `ṗ < 0`. The sine moment of `Y` (second comparison) and the mass bound
`(1 − κL/2)(L − m_L) > 1/4` give the bound. -/
theorem init_response_cut {s a κ L d dp : ℝ} {Y₁ Y₂ R y₁ y₂ : ℝ → ℝ} (hs : 0 < s)
    (hsg : 0.93 ≤ s) (hs1 : s ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 7 / 20) (hκa : κ * s = a)
    (hL0 : 0 < L) (hL1 : L ≤ 0.966) (hLlen : 2 / 3 < L) (hd0 : 0 ≤ d) (hdL : d ≤ L)
    (hY₁c : Continuous Y₁) (hY₂c : Continuous Y₂) (hYj : Y₁ d = Y₂ d)
    (hVle : ∀ x ∈ Icc 0 L, pw d Y₁ Y₂ L ≤ pw d Y₁ Y₂ x) (hVgt : 2 / 3 < pw d Y₁ Y₂ L)
    (hsec : ∀ q : ℝ → ℝ, Continuous q → RatioSin q L →
      0 ≤ ∫ x in (0 : ℝ)..L, q x * (pw d Y₁ Y₂ x - 1))
    (hRc : Continuous R) (hRY : ∀ x ∈ Icc 0 d, Y₁ x - a ≤ R x)
    (hy₁ : ∀ x, HasDerivAt y₁ (κ * y₁ x + (R x - exp (-κ * x) * dp / 2) / s ^ 2) x)
    (hy₂ : ∀ x, HasDerivAt y₂ (κ * y₂ x + (Y₂ x - a) / s ^ 2) x) (hyj : y₁ d = y₂ d)
    (hsine : (∫ x in (0 : ℝ)..d, y₁ x * sin x) + ∫ x in d..L, y₂ x * sin x = 0)
    (hdp : dp < 0) :
    (1 - a) / 4 < -(s * y₁ 0) := by
  have hpi := pi_gt_three
  have hLπ2 : L < π / 2 := by linarith
  have hLπ : L < π := by linarith
  have hκ0 : 0 ≤ κ := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hs; linarith
  have hκ1 : κ < 0.377 := by
    by_contra h; push Not at h
    have := mul_le_mul h hsg (by norm_num) hκ0
    norm_num at this; linarith
  have hS := Sk_pos κ hL0 hLπ.le
  have hs2 : 0 < s ^ 2 := by positivity
  have hF₁c : Continuous fun x => (R x - exp (-κ * x) * dp / 2) / s ^ 2 := by fun_prop
  have hF₂c : Continuous fun x => (Y₂ x - a) / s ^ 2 := by fun_prop
  have iW := pw_identity (κ := κ) (α := 0) (β := -(1 / Sk κ L)) (d := d) (L := L)
    (g := Wk κ L) (g' := fun x => -κ * Wk κ L x - sin x / Sk κ L) (hasDerivAt_Wk κ L)
    (fun x => by ring) hy₁ hy₂ hF₁c hF₂c hyj
  rw [Wk_self, Wk_zero κ hS.ne', hsine] at iW
  have hWc : Continuous (Wk κ L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wk κ L x).continuousAt
  have hpwc : Continuous (pw d Y₁ Y₂) := continuous_pw' hY₁c hY₂c hYj
  set G : ℝ → ℝ := fun x => exp (-κ * x) * WL L x with hG
  have hGc : Continuous G := by have := continuous_WL L; simp only [hG]; fun_prop
  have hG0 : ∀ x ∈ Icc 0 L, 0 ≤ G x := fun x hx =>
    mul_nonneg (exp_pos _).le (WL_nonneg hL0 hLπ.le hx)
  have hYa : ∀ x ∈ Icc 0 L, 0 ≤ (pw d Y₁ Y₂ x - a) / s ^ 2 := fun x hx => by
    apply div_nonneg _ hs2.le; linarith [hVle x hx]
  have h1 : ∫ x in (0 : ℝ)..d, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2) ≤
      ∫ x in (0 : ℝ)..d, Wk κ L x * ((R x - exp (-κ * x) * dp / 2) / s ^ 2) := by
    refine integral_mono_on hd0 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have hx' : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hdL⟩
    have hWG := Wk_ge hκ0 hL0 hLπ.le hx'.1 hx'.2
    have hF : (pw d Y₁ Y₂ x - a) / s ^ 2 ≤ (R x - exp (-κ * x) * dp / 2) / s ^ 2 := by
      rw [pw_le' hx.2]
      apply div_le_div_of_nonneg_right _ hs2.le
      have := mul_neg_of_pos_of_neg (exp_pos (-κ * x)) hdp
      linarith [hRY x hx]
    exact mul_le_mul hWG hF (hYa x hx') ((hG0 x hx').trans hWG)
  have h2 : ∫ x in d..L, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2) ≤
      ∫ x in d..L, Wk κ L x * ((Y₂ x - a) / s ^ 2) := by
    refine integral_mono_on hdL (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have hx' : x ∈ Icc 0 L := ⟨hd0.trans hx.1, hx.2⟩
    have hWG := Wk_ge hκ0 hL0 hLπ.le hx'.1 hx'.2
    have hYa' := hYa x hx'
    rw [pw_ge' hYj hx.1] at hYa' ⊢
    exact mul_le_mul hWG le_rfl hYa' ((hG0 x hx').trans hWG)
  have hsplit : ∫ x in (0 : ℝ)..L, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2) =
      (∫ x in (0 : ℝ)..d, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2)) +
        ∫ x in d..L, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2) :=
    (integral_add_adjacent_intervals (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hI : ∫ x in (0 : ℝ)..L, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2) ≤ -y₁ 0 := by
    rw [hsplit]; simp only [mul_zero, zero_mul, zero_add, one_mul] at iW; linarith
  have hrG : RatioSin G L :=
    (ratio_of_anti hLπ2.le (antitoneOn_expWL hκ0 hL0 hLπ.le) hG0).2
  have hsc := hsec G hGc hrG
  have h3 := integral_expWL_ge hκ0 hL0 hLπ.le
  have e : ∫ x in (0 : ℝ)..L, G x * ((pw d Y₁ Y₂ x - a) / s ^ 2) =
      ((∫ x in (0 : ℝ)..L, G x * (pw d Y₁ Y₂ x - 1)) + (1 - a) * ∫ x in (0 : ℝ)..L, G x) /
        s ^ 2 := by
    rw [← integral_const_mul, ← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← integral_div]
    congr 1; funext x; ring
  rw [e] at hI
  have hnum := sine_numeric hκ1 hLlen hL1 (mL_lt hL0 hL1)
  have h1a : 0 < 1 - a := by linarith
  have k1 : (1 - a) * ((1 - κ * L / 2) * (L - mL L)) ≤ -y₁ 0 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left h3 h1a.le
    have h1' := (div_le_iff₀ hs2).mp hI
    linarith
  have k2 : (1 - a) / 4 < (1 - a) * ((1 - κ * L / 2) * (L - mL L)) := by
    have := mul_lt_mul_of_pos_left hnum h1a; linarith
  have h0 : 0 < -y₁ 0 := by
    have : 0 < -y₁ 0 * s ^ 2 := by linarith
    exact pos_of_mul_pos_left this hs2.le
  have k3 : -y₁ 0 * s ^ 2 ≤ -y₁ 0 * s := by
    have : s ^ 2 ≤ s := by nlinarith
    exact mul_le_mul_of_nonneg_left this h0.le
  linarith

/-- **The final response at a match, (16.22)**: `s² V̇ ≥ m_L (V − a + (v − V)/4)`, from the
chord of the reflected arm, `P^k ≥ 1 − W_L` and the centroid bound. -/
theorem final_response_cut {s a κ L d dp : ℝ} {Y₁ Y₂ R y₁ y₂ : ℝ → ℝ} (hs : 0 < s)
    (hκ0 : 0 ≤ κ) (hL0 : 0 < L) (hLπ : L < π) (hd0 : 0 ≤ d) (hdL : d ≤ L)
    (hY₁c : Continuous Y₁) (hY₂c : Continuous Y₂) (hYj : Y₁ d = Y₂ d)
    (hVle : ∀ x ∈ Icc 0 L, pw d Y₁ Y₂ L ≤ pw d Y₁ Y₂ x) (hVa : a < pw d Y₁ Y₂ L)
    (hchord : ∀ x ∈ Icc 0 L, pw d Y₁ Y₂ L + (Y₁ 0 - pw d Y₁ Y₂ L) * (1 - x / L) ≤ pw d Y₁ Y₂ x)
    (hRc : Continuous R) (hRY : ∀ x ∈ Icc 0 d, Y₁ x - a ≤ R x)
    (hy₁ : ∀ x, HasDerivAt y₁ (κ * y₁ x + (R x - exp (-κ * x) * dp / 2) / s ^ 2) x)
    (hy₂ : ∀ x, HasDerivAt y₂ (κ * y₂ x + (Y₂ x - a) / s ^ 2) x) (hyj : y₁ d = y₂ d)
    (hsine : (∫ x in (0 : ℝ)..d, y₁ x * sin x) + ∫ x in d..L, y₂ x * sin x = 0)
    (hdp : dp < 0) :
    mL L * (pw d Y₁ Y₂ L - a + (Y₁ 0 - pw d Y₁ Y₂ L) / 4) ≤ s ^ 2 * y₂ L := by
  have hS := Sk_pos κ hL0 hLπ.le
  have hs2 : 0 < s ^ 2 := by positivity
  have hF₁c : Continuous fun x => (R x - exp (-κ * x) * dp / 2) / s ^ 2 := by fun_prop
  have hF₂c : Continuous fun x => (Y₂ x - a) / s ^ 2 := by fun_prop
  have iP := pw_identity (κ := κ) (α := 0) (β := exp (κ * L) / Sk κ L) (d := d) (L := L)
    (g := Pk κ L) (g' := fun x => -κ * Pk κ L x + exp (κ * L) / Sk κ L * sin x)
    (hasDerivAt_Pk κ L) (fun x => by ring) hy₁ hy₂ hF₁c hF₂c hyj
  rw [Pk_self κ hS.ne', Pk_zero, hsine] at iP
  have hPc : Continuous (Pk κ L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Pk κ L x).continuousAt
  have hWc := continuous_WL L
  set A := pw d Y₁ Y₂ L - a with hA
  set B := Y₁ 0 - pw d Y₁ Y₂ L with hB
  have hB0 : 0 ≤ B := by
    have := hVle 0 ⟨le_rfl, hL0.le⟩; rw [pw_le' hd0] at this; rw [hB]; linarith
  set c : ℝ → ℝ := fun x => (1 - WL L x) * (A + B * (1 - x / L)) / s ^ 2 with hc
  have hcc : Continuous c := by simp only [hc]; fun_prop
  have hpt : ∀ x ∈ Icc 0 L, ∀ F : ℝ, (pw d Y₁ Y₂ x - a) / s ^ 2 ≤ F → c x ≤ Pk κ L x * F := by
    intro x hx F hF
    have hW1 : 0 ≤ 1 - WL L x := by linarith [WL_le_one hL0 hLπ.le x]
    have hPW := Pk_ge hκ0 hL0 hLπ hx.1 hx.2
    have hch := hchord x hx
    have hcF : (A + B * (1 - x / L)) / s ^ 2 ≤ F :=
      le_trans (div_le_div_of_nonneg_right (by rw [hA, hB]; linarith) hs2.le) hF
    have hc0 : 0 ≤ (A + B * (1 - x / L)) / s ^ 2 := by
      apply div_nonneg _ hs2.le
      have : 0 ≤ 1 - x / L := by rw [sub_nonneg, div_le_one hL0]; exact hx.2
      have := mul_nonneg hB0 this
      rw [hA]; linarith
    simp only [hc]
    rw [mul_div_assoc]
    exact mul_le_mul hPW hcF hc0 (hW1.trans hPW)
  have h1 : ∫ x in (0 : ℝ)..d, c x ≤
      ∫ x in (0 : ℝ)..d, Pk κ L x * ((R x - exp (-κ * x) * dp / 2) / s ^ 2) := by
    refine integral_mono_on hd0 (hcc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    refine hpt x ⟨hx.1, hx.2.trans hdL⟩ _ ?_
    rw [pw_le' hx.2]
    apply div_le_div_of_nonneg_right _ hs2.le
    have := mul_neg_of_pos_of_neg (exp_pos (-κ * x)) hdp
    linarith [hRY x hx]
  have h2 : ∫ x in d..L, c x ≤ ∫ x in d..L, Pk κ L x * ((Y₂ x - a) / s ^ 2) := by
    refine integral_mono_on hdL (hcc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    refine hpt x ⟨hd0.trans hx.1, hx.2⟩ _ ?_
    rw [pw_ge' hYj hx.1]
  have hsplit : ∫ x in (0 : ℝ)..L, c x = (∫ x in (0 : ℝ)..d, c x) + ∫ x in d..L, c x :=
    (integral_add_adjacent_intervals (hcc.intervalIntegrable _ _)
      (hcc.intervalIntegrable _ _)).symm
  have hI : ∫ x in (0 : ℝ)..L, c x ≤ y₂ L := by
    rw [hsplit]; simp only [mul_zero, zero_mul, zero_add, one_mul, sub_zero] at iP; linarith
  have hch := chord_integral (A := A) hL0 hLπ.le hB0
  have e : ∫ x in (0 : ℝ)..L, c x = (∫ x in (0 : ℝ)..L, (1 - WL L x) * (A + B * (1 - x / L))) /
      s ^ 2 := by simp only [hc]; rw [integral_div]
  rw [e, div_le_iff₀ hs2] at hI
  linarith

/-! ## The gain at a Gerver match -/

variable {L d : ℝ}

/-- `E = e^{-κd}`, `κ = a/s`. -/
def EA (L d θ : ℝ) : ℝ := exp (-(-cos θ / sin θ) * d)

/-- **The fixed-length gain at a match** (proof of Lemma 16.3.1, "Both ends of the reflected arm"
and "The two arms move apart", in `θ`-units). Let `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max`,
`0 ≤ d ≤ L`, `L > 2/3`, and let the arms match at the cut, `V = X(d)`. Then `ṗ < 0`, the initial
response satisfies `−s v̇ > (1 − a)/4`, and with `r E = E/s`,
`𝒟_θ + rE ṗ > max(0, rE · y/(1 + y))`, `y = (v − 1)/2`, where `𝒟_θ = V_θ − ∂_θ X(d)`. -/
theorem gain_match {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) (hLlen : 2 / 3 < L) (hmatch : VT L d θ = XA L d θ d) :
    dpA L d θ < 0 ∧ (1 + cos θ) / 4 < -(sin θ * dYA1 L d θ 0) ∧
      0 < dYA2 L d θ L - dXA L d θ d + EA L d θ / sin θ * dpA L d θ ∧
      EA L d θ / sin θ * ((vT L d θ - 1) / 2 / (1 + (vT L d θ - 1) / 2)) <
        dYA2 L d θ L - dXA L d θ d + EA L d θ / sin θ * dpA L d θ := by
  obtain ⟨hp, hv, hV, hy₁, hy₂, hj, hR, hY1, hY2, hsine, hcos⟩ := var_data hθ hL0 hL hd
  have h := prm_of hθ hL0 hL
  have hM := h.setup hd
  have hs := h.s_pos
  have hsg := h.s_ge
  have hs1 := h.s_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hLπ := L_le_pi_of hL0 hL
  have hU := mem_Ud hθ hL0 hL hd
  have hL1 := h.L_le
  -- Lemma 16.2.1: `ṗ < 0`
  have hD : 1 - cos L < 2 * sin θ ^ 2 := by
    have h1 := one_sub_sq_div_two_le_cos (x := L)
    have h2 : L ^ 2 ≤ 0.966 ^ 2 := pow_le_pow_left₀ hL0.le hL1 2
    nlinarith
  have hRc : Continuous (RA L d θ) := continuous_RA hs.ne'
  have hY₁c : Continuous (YA1 L d θ) := hM.contY₁
  have hY₂c : Continuous (YA2 L d θ) := hM.contY₂
  have hR₂c : Continuous fun x => YA2 L d θ x - -cos θ := hY₂c.sub continuous_const
  obtain ⟨hdp, -, -⟩ := lem1621_cut_core (κ := -cos θ / sin θ) (s := sin θ) (R₁ := RA L d θ)
    (R₂ := fun x => YA2 L d θ x - -cos θ) h.k_nonneg hs hL0 h.L_lt_pi hd.1 hd.2 hD hRc hR₂c
    hy₁ hy₂ hj (fun x hx => lt_of_lt_of_le (hY1 x hx) (hR x hx)) hY2 hsine hcos
  have hdp' : dpA L d θ < 0 := hdp
  -- the arms at the cut
  have hYj : YA1 L d θ d = YA2 L d θ d := hM.junction
  have hwpw : pw d (YA1 L d θ) (YA2 L d θ) L = VT L d θ := by
    rw [pw_ge' hYj hd.2]
    exact (sol_moments hs.ne' (h.Mden_pos hd).ne' h.Sk_ne).2.2
  have hv0 : YA1 L d θ 0 = vT L d θ := L1622.Y1_zero _ _ _ _
  have hVgt : 2 / 3 < VT L d θ := by have := hM.V_gt; rwa [← hwpw]
  have hVlt : VT L d θ < 1 := by have := hM.V_lt_one; rwa [← hwpw]
  -- the initial response
  have hinit := init_response_cut (Y₁ := YA1 L d θ) (Y₂ := YA2 L d θ) (R := RA L d θ)
    (y₁ := dYA1 L d θ) (y₂ := dYA2 L d θ) (κ := -cos θ / sin θ) (dp := dpA L d θ) hs hsg hs1
    ha0 ha1 (div_mul_cancel₀ _ hs.ne') hL0 hL1 hLlen hd.1 hd.2 hY₁c hY₂c hYj
    (fun x hx => hM.V_le hx) hM.V_gt (fun q hq hr => hM.second_comparison hq hr) hRc
    hR hy₁ hy₂ hj hsine hdp
  -- the chord response (16.22)
  have hXd : Xs (-cos θ) (sin θ) L d d ≤ 1 := by
    have : XA L d θ d = Xs (-cos θ) (sin θ) L d d := rfl
    rw [← this, ← hmatch]; exact hVlt.le
  have hfin := final_response_cut (Y₁ := YA1 L d θ) (Y₂ := YA2 L d θ) (R := RA L d θ)
    (y₁ := dYA1 L d θ) (y₂ := dYA2 L d θ) (κ := -cos θ / sin θ) (dp := dpA L d θ) hs
    h.k_nonneg hL0 h.L_lt_pi hd.1 hd.2 hY₁c hY₂c hYj (fun x hx => hM.V_le hx)
    (by have := hM.V_gt; linarith) (fun x hx => chord_match hM hXd hx) hRc hR hy₁ hy₂ hj
    hsine hdp
  rw [hwpw, hv0] at hfin
  -- (16.13) at the cut and the endpoint formula
  have hCb := cheb_XA (L := L) (d := d) hs h.k_nonneg hd.1
  have hEF := dXA_formula hL0 hLπ hU d
  rw [← hmatch] at hCb hEF
  -- the final comparison
  set w := VT L d θ with hw
  set u := uT L d θ with hu
  set vv := vT L d θ with hvv
  set m := mL L with hm
  set E := EA L d θ with hE
  set dp := dpA L d θ with hdpdef
  have hEF' : sin θ * dXA L d θ d = -cos θ * w + E * dp - jA L d θ d / sin θ ^ 2 := hEF
  have hu0 : 0 < u := h.uSol_pos hd
  have hule : u ≤ kL L / (1 + -cos θ) := hM.u_le
  have hvle : vv - 1 ≤ (1 - -cos θ) * (L - m) / sin θ := by
    have : YA1 L d θ 0 - 1 ≤ (1 - -cos θ) * (L - mL L) / sin θ := hM.v_le
    rwa [hv0] at this
  have hwv : w ≤ vv := by
    have : pw d (YA1 L d θ) (YA2 L d θ) L ≤ pw d (YA1 L d θ) (YA2 L d θ) 0 :=
      hM.V_le (x := 0) ⟨le_rfl, hL0.le⟩
    rw [hwpw, pw_le' hd.1, hv0] at this; exact this
  have hsharp : sin θ * (1 - w) ≤ m * (1 - -cos θ * w) := by
    have : sin θ * (1 - pw d (YA1 L d θ) (YA2 L d θ) L) ≤
        mL L * (1 - -cos θ * pw d (YA1 L d θ) (YA2 L d θ) L) := sharp_one_sub_V hM
    rwa [hwpw] at this
  have hEeq : 1 - -cos θ * w = (1 - -cos θ * u) * E := by
    have := one_sub_aX hM d
    have e : Xs (-cos θ) (sin θ) L d d = w := hmatch.symm
    rw [e] at this
    exact this
  have hsa : sin θ ^ 2 + (-cos θ) ^ 2 = 1 := by rw [neg_sq]; exact sin_sq_add_cos_sq θ
  have key := gain_numeric hs hsa ha0 ha1 hL0 (by linarith) (third_le_mL hL0 hLπ)
    (mL_lt hL0 hL1) hu0 hule (kLmL1608 L hL0 hL1) hVgt hVlt hsharp hvle hwv hEeq
  obtain ⟨hpos, hlt⟩ := key
  -- `s² G ≥ m(…) + s(…)` with `G = 𝒟_θ + rE ṗ`
  have k1 : (w ^ 2 - u ^ 2) / 2 - -cos θ * w ≤ sin θ * (E / sin θ * dp - dXA L d θ d) := by
    have e : sin θ * (E / sin θ * dp - dXA L d θ d) = E * dp - sin θ * dXA L d θ d := by
      field_simp
    rw [e, hEF']; linarith
  have hs2 : 0 < sin θ ^ 2 := by positivity
  have hG : m * (w - -cos θ + (vv - w) / 4) + sin θ * ((w ^ 2 - u ^ 2) / 2 - -cos θ * w) ≤
      sin θ ^ 2 * (dYA2 L d θ L - dXA L d θ d + E / sin θ * dp) := by
    have e : sin θ ^ 2 * (dYA2 L d θ L - dXA L d θ d + E / sin θ * dp) =
        sin θ ^ 2 * dYA2 L d θ L + sin θ * (sin θ * (E / sin θ * dp - dXA L d θ d)) := by ring
    rw [e]
    have k2 := mul_le_mul_of_nonneg_left k1 hs.le
    linarith
  refine ⟨hdp', by linarith, ?_, ?_⟩
  · have := lt_of_lt_of_le hpos hG
    exact pos_of_mul_pos_right this hs2.le
  · have h1 := lt_of_lt_of_le hlt hG
    have e : sin θ * E * ((vv - 1) / 2 / (1 + (vv - 1) / 2)) =
        sin θ ^ 2 * (E / sin θ * ((vv - 1) / 2 / (1 + (vv - 1) / 2))) := by
      field_simp
    rw [e] at h1
    exact lt_of_mul_lt_mul_left h1 hs2.le

/-- **The fixed-length gain, first inequality of (16.21)** (proof of Lemma 16.3.1, in
`θ`-units): at a match `V = X(d)` with `L > 2/3`, `𝒟_θ = V_θ − ∂_θ X(d)` satisfies
`𝒟_θ > rE max(0, ℓ)` with `ℓ = 1 − 2Φ_θ` (the paper's `ℓ̇∗ = s² ℓ`, `𝒟̇ = s² 𝒟_θ`). Here
`𝒟_θ` is the `θ`-derivative of `V − X(d)` at fixed `(L, d)`. -/
theorem gain_theta {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) (hLlen : 2 / 3 < L) (hmatch : VT L d θ = XA L d θ d) :
    HasDerivAt (fun t => VT L d t - XA L d t d) (dYA2 L d θ L - dXA L d θ d) θ ∧
      EA L d θ / sin θ * max 0 (1 - 2 * deriv (PhT L d) θ) <
        dYA2 L d θ L - dXA L d θ d := by
  have hLπ := L_le_pi_of hL0 hL
  have hU := mem_Ud hθ hL0 hL hd
  have hV := (var_data hθ hL0 hL hd).2.2.1
  refine ⟨hV.sub (hasDerivAt_dXA hL0 hLπ hU d), ?_⟩
  obtain ⟨hdp, hdv, hG0, hGY⟩ := gain_match hθ hL0 hL hd hLlen hmatch
  have hph := (phase_theta hθ hL0 hL hd).2 hdp.le hdv
  have hs := (prm_of hθ hL0 hL).s_pos
  have hr : 0 < EA L d θ / sin θ := div_pos (exp_pos _) hs
  have hrp : EA L d θ / sin θ * dpA L d θ < 0 := mul_neg_of_pos_of_neg hr hdp
  rcases le_or_gt (1 - 2 * deriv (PhT L d) θ) 0 with hm | hm
  · rw [max_eq_left hm, mul_zero]; linarith
  · rw [max_eq_right hm.le]
    have := mul_le_mul_of_nonneg_left
      (show 1 - 2 * deriv (PhT L d) θ ≤ (vT L d θ - 1) / 2 / (1 + (vT L d θ - 1) / 2) -
        dpA L d θ by linarith) hr.le
    nlinarith

end AngledSofa.Paper.L1631G
