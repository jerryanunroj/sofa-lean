import SofaProof.FiveSofa.MomentsAbstract

/-!
# The endpoint responses of Section 16.1.2, abstractly

We treat a linear equation `y' = κ y + F` on `[0, L]` with vanishing sine moment
`∫₀^L y sin x dx = 0`. The paper's notation is `k = κ ≥ 0` and `f∗ = F`.

* `Kk κ L t = sin t - sin L · e^{κ(L - t)} S(t)/S(L)`, with `S(t) = ∫₀^t e^{κx} sin x dx`, is the
  cosine-moment response `K^k(t) = sin t - sin L · P^k(t)` of Section 16.1.2.
* `adjoint_identity`: `-∫₀^L y cos x dx = ∫₀^L K^k F`, the response of the negative cosine
  moment. We prove it by one integration by parts, since `K^k` solves the adjoint two-point
  problem `K' + κK = cos t + μ sin t`, `K(0) = K(L) = 0`.
* `Kk_pos`: `0 < K^k(t)` on `(0, L)` (Section 16.1.2, `0 < K^k ≤ K_L`), and
  `Kk_le_sin`: `K^k(t) ≤ sin t`.
* `endpoint_signs`: if `F > 0` on `(0, L)`, then `y(0) < 0 < y(L)`. This is the strict increase
  of `J_f` in the proof of Lemma 16.2.1.
* `lem1621_core`: the abstract proof of Lemma 16.2.1, (16.12). If the forcing is
  `(R - e^{-κx} ṗ/2)/s²` with `R > 0` and `ṗ = ∫ y cos`, then `ṗ < 0`, `y(0) < 0 < y(L)`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set intervalIntegral

/-- `S(t) = ∫₀^t e^{κx} sin x dx`. -/
def Sk (κ t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, exp (κ * x) * sin x

/-- The cosine-moment response `K^k(t) = sin t - sin L · P^k(t)` of Section 16.1.2, with
`P^k(t) = e^{κ(L-t)} S(t)/S(L)`. -/
def Kk (κ L t : ℝ) : ℝ := sin t - sin L * exp (κ * (L - t)) * Sk κ t / Sk κ L

theorem hasDerivAt_Sk (κ t : ℝ) : HasDerivAt (Sk κ) (exp (κ * t) * sin t) t :=
  (Continuous.integral_hasStrictDerivAt (f := fun x => exp (κ * x) * sin x) (by fun_prop) 0
    t).hasDerivAt

theorem Sk_zero (κ : ℝ) : Sk κ 0 = 0 := by simp [Sk]

theorem Sk_nonneg (κ : ℝ) {t : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ π) : 0 ≤ Sk κ t :=
  intervalIntegral.integral_nonneg h0 fun _ hx =>
    mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hπ))

theorem Sk_pos (κ : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t ≤ π) : 0 < Sk κ t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x hx => mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le hπ))) h0

theorem Kk_zero (κ L : ℝ) : Kk κ L 0 = 0 := by simp [Kk, Sk_zero]

theorem Kk_self (κ : ℝ) {L : ℝ} (hS : Sk κ L ≠ 0) : Kk κ L L = 0 := by
  simp only [Kk, sub_self, mul_zero, exp_zero, mul_one]
  field_simp
  ring

/-- `K' = cos t - κ K + (κ - ν) sin t` with `ν = sin L · e^{κL}/S(L)`. -/
theorem hasDerivAt_Kk (κ L t : ℝ) :
    HasDerivAt (Kk κ L)
      (cos t - κ * Kk κ L t + (κ - sin L * exp (κ * L) / Sk κ L) * sin t) t := by
  have h1 : HasDerivAt (fun t => exp (κ * (L - t))) (exp (κ * (L - t)) * (κ * (0 - 1))) t :=
    (((hasDerivAt_const t L).sub (hasDerivAt_id t)).const_mul κ).exp
  have h2 := (((h1.const_mul (sin L)).mul (hasDerivAt_Sk κ t)).div_const (Sk κ L))
  have h3 := (hasDerivAt_sin t).sub h2
  refine h3.congr_deriv ?_
  have e : exp (κ * (L - t)) * exp (κ * t) = exp (κ * L) := by rw [← exp_add]; ring_nf
  simp only [Kk]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(sin L) * sin t * (Sk κ L)⁻¹) * e

/-- `K^k ≤ sin t` on `[0, L]`, since `P^k ≥ 0`. -/
theorem Kk_le_sin (κ : ℝ) {L t : ℝ} (hL : 0 < L) (hLπ : L ≤ π) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    Kk κ L t ≤ sin t := by
  have hS := Sk_pos κ hL hLπ
  have hSt := Sk_nonneg κ ht0 (htL.trans hLπ)
  have hsL := sin_nonneg_of_nonneg_of_le_pi hL.le hLπ
  have : 0 ≤ sin L * exp (κ * (L - t)) * Sk κ t / Sk κ L := by positivity
  simp only [Kk]
  linarith

/-- **The cosine-moment response** (Section 16.1.2): for `y' = κ y + F` with vanishing sine
moment, `-∫₀^L y cos = ∫₀^L K^k F`. -/
theorem adjoint_identity {κ L : ℝ} (hS : Sk κ L ≠ 0) {y F : ℝ → ℝ}
    (hyc : Continuous y) (hFc : Continuous F) (hy : ∀ x, HasDerivAt y (κ * y x + F x) x)
    (hsine : ∫ x in (0 : ℝ)..L, y x * sin x = 0) :
    ∫ x in (0 : ℝ)..L, Kk κ L x * F x = -∫ x in (0 : ℝ)..L, y x * cos x := by
  set μ := κ - sin L * exp (κ * L) / Sk κ L with hμ
  have hKc : Continuous (Kk κ L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Kk κ L x).continuousAt
  have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x => Kk κ L x * y x)
      (y x * cos x + μ * (y x * sin x) + Kk κ L x * F x) x := by
    intro x _
    refine ((hasDerivAt_Kk κ L x).mul (hy x)).congr_deriv ?_
    rw [hμ]; ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Kk_self κ hS, Kk_zero, zero_mul, zero_mul, sub_zero] at hI
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, hsine] at hI
  linarith

/-- The sign identity `sin t₀ (cos t + μ sin t) = sin (t₀ - t) + sin t (cos t₀ + μ sin t₀)`. -/
theorem sign_identity (μ t t₀ : ℝ) :
    sin t₀ * (cos t + μ * sin t) = sin (t₀ - t) + sin t * (cos t₀ + μ * sin t₀) := by
  rw [sin_sub]; ring

/-- **`K^k > 0` on `(0, L)`** (Section 16.1.2). With `Q = e^{κt} K^k`, `Q(0) = Q(L) = 0` and
`Q' = e^{κt}(cos t + μ sin t)` changes sign once, from `+` to `-`. -/
theorem Kk_pos (κ : ℝ) {L t : ℝ} (hL : 0 < L) (hLπ : L < π) (ht : t ∈ Ioo 0 L) :
    0 < Kk κ L t := by
  have hS := Sk_pos κ hL hLπ.le
  set μ := κ - sin L * exp (κ * L) / Sk κ L with hμ
  set Q : ℝ → ℝ := fun t => exp (κ * t) * Kk κ L t with hQ
  have hQd : ∀ x, HasDerivAt Q (exp (κ * x) * (cos x + μ * sin x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => exp (κ * t)) (exp (κ * x) * (κ * 1)) x :=
      ((hasDerivAt_id x).const_mul κ).exp
    refine (h1.mul (hasDerivAt_Kk κ L x)).congr_deriv ?_
    rw [hμ]; ring
  have hQ0 : Q 0 = 0 := by simp [hQ, Kk_zero]
  have hQL : Q L = 0 := by simp [hQ, Kk_self κ hS.ne']
  have hint : ∀ a b, ∫ x in a..b, exp (κ * x) * (cos x + μ * sin x) = Q b - Q a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hst := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hLπ)
  by_contra hneg
  push Not at hneg
  have hQt : Q t ≤ 0 := by
    simp only [hQ]; exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hneg
  rcases le_or_gt (cos t + μ * sin t) 0 with hc | hc
  · -- `Q` decreases strictly on `[t, L]`
    have hpos : 0 < ∫ x in t..L, -(exp (κ * x) * (cos x + μ * sin x)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) ht.2
      have hsx := sin_pos_of_pos_of_lt_pi (ht.1.trans hx.1) (hx.2.trans hLπ)
      have hd := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx.1) (by linarith [hx.2, ht.1])
      have e := sign_identity μ x t
      rw [show t - x = -(x - t) by ring, sin_neg] at e
      have h1 : sin t * (cos x + μ * sin x) < 0 := by
        rw [e]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hsx.le hc]
      have h2 : cos x + μ * sin x < 0 := by
        by_contra h2; push Not at h2; nlinarith
      have := mul_neg_of_pos_of_neg (exp_pos (κ * x)) h2
      linarith
    rw [intervalIntegral.integral_neg, hint, hQL] at hpos
    linarith
  · -- `Q` increases strictly on `[0, t]`
    have hpos : 0 < ∫ x in (0 : ℝ)..t, exp (κ * x) * (cos x + μ * sin x) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) ht.1
      have hsx := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, ht.2])
      have hd := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx.2) (by linarith [hx.1, ht.2])
      have e := sign_identity μ x t
      have h1 : 0 < sin t * (cos x + μ * sin x) := by
        rw [e]; nlinarith [mul_pos hsx hc]
      have h2 : 0 < cos x + μ * sin x := by
        by_contra h2; push Not at h2; nlinarith
      exact mul_pos (exp_pos _) h2
    rw [hint, hQ0] at hpos
    linarith

/-- **The endpoint signs**: for `y' = κ y + F` with `F > 0` on `(0, L)` and vanishing sine
moment, `y(0) < 0 < y(L)`. With `z = e^{-κx} y`, `z' = e^{-κx} F > 0`; this is the strict
increase of `J_f` (Section 16.1.2, proof of Lemma 16.2.1). -/
theorem endpoint_signs {κ L : ℝ} (hL : 0 < L) (hLπ : L ≤ π) {y F : ℝ → ℝ}
    (hFc : Continuous F) (hy : ∀ x, HasDerivAt y (κ * y x + F x) x)
    (hF : ∀ x ∈ Ioo 0 L, 0 < F x) (hsine : ∫ x in (0 : ℝ)..L, y x * sin x = 0) :
    y 0 < 0 ∧ 0 < y L := by
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  set z : ℝ → ℝ := fun x => exp (-κ * x) * y x with hz
  have hzd : ∀ x, HasDerivAt z (exp (-κ * x) * F x) x := by
    intro x
    have h1 : HasDerivAt (fun t => exp (-κ * t)) (exp (-κ * x) * (-κ * 1)) x :=
      ((hasDerivAt_id x).const_mul (-κ)).exp
    refine (h1.mul (hy x)).congr_deriv ?_
    ring
  have hzinc : ∀ a b, 0 ≤ a → a < b → b ≤ L → z a < z b := by
    intro a b ha hab hb
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hzd x)
      ((by fun_prop : Continuous fun x => exp (-κ * x) * F x).intervalIntegrable a b)
    have hpos : 0 < ∫ x in a..b, exp (-κ * x) * F x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun x hx => mul_pos (exp_pos _) (hF x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩)) hab
    linarith
  have hy_eq : ∀ x, y x = exp (κ * x) * z x := by
    intro x
    simp only [hz]
    rw [← mul_assoc, ← exp_add, show κ * x + -κ * x = 0 by ring, exp_zero, one_mul]
  have hz0 : z 0 = y 0 := by simp [hz]
  have hzL : z L = exp (-κ * L) * y L := rfl
  constructor
  · by_contra h
    push Not at h
    have hpos : 0 < ∫ x in (0 : ℝ)..L, y x * sin x := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) hL
      have := hzinc 0 x le_rfl hx.1 hx.2.le
      rw [hy_eq]
      exact mul_pos (mul_pos (exp_pos _) (by linarith)) (sin_pos_of_pos_of_lt_pi hx.1
        (hx.2.trans_le hLπ))
    linarith
  · by_contra h
    push Not at h
    have hzL0 : z L ≤ 0 := by
      rw [hzL]; exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h
    have hneg : 0 < ∫ x in (0 : ℝ)..L, -(y x * sin x) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) hL
      have := hzinc x L hx.1.le hx.2 le_rfl
      rw [hy_eq]
      have hs := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le hLπ)
      have : exp (κ * x) * z x < 0 := mul_neg_of_pos_of_neg (exp_pos _) (by linarith)
      nlinarith
    rw [intervalIntegral.integral_neg] at hneg
    linarith

/-- **Lemma 16.2.1, abstractly** (16.12). Let `y' = κ y + (R - e^{-κx} ṗ/2)/s²` on `[0, L]`, with
`R > 0`, vanishing sine moment and cosine moment `ṗ`. Then `ṗ < 0`, `y(0) < 0` and `y(L) > 0`.
The cosine moment gives `-ṗ D∗ = ∫ K^k R / s² > 0` with `1 - D∗ = ∫ K^k e^{-κx}/(2s²) ≤
(1 - cos L)/(2s²) < 1`. -/
theorem lem1621_core {κ s L dp : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hL : 0 < L) (hLπ : L < π)
    (hD : 1 - cos L < 2 * s ^ 2) {y R : ℝ → ℝ} (hRc : Continuous R)
    (hy : ∀ x, HasDerivAt y (κ * y x + (R x - exp (-κ * x) * dp / 2) / s ^ 2) x)
    (hR : ∀ x ∈ Icc 0 L, 0 < R x) (hsine : ∫ x in (0 : ℝ)..L, y x * sin x = 0)
    (hcos : ∫ x in (0 : ℝ)..L, y x * cos x = dp) :
    dp < 0 ∧ y 0 < 0 ∧ 0 < y L := by
  have hS := Sk_pos κ hL hLπ.le
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have hKc : Continuous (Kk κ L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Kk κ L x).continuousAt
  have hadj := adjoint_identity hS.ne' hyc (by fun_prop) hy hsine
  rw [hcos] at hadj
  have e : ∫ x in (0 : ℝ)..L, Kk κ L x * ((R x - exp (-κ * x) * dp / 2) / s ^ 2) =
      (∫ x in (0 : ℝ)..L, Kk κ L x * R x) / s ^ 2 -
        dp / (2 * s ^ 2) * ∫ x in (0 : ℝ)..L, Kk κ L x * exp (-κ * x) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    field_simp
  rw [e] at hadj
  have hI1 : 0 < ∫ x in (0 : ℝ)..L, Kk κ L x * R x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => mul_pos (Kk_pos κ hL hLπ hx) (hR x ⟨hx.1.le, hx.2.le⟩)) hL
  have hI2 : ∫ x in (0 : ℝ)..L, Kk κ L x * exp (-κ * x) ≤ 1 - cos L := by
    have h1 : ∫ x in (0 : ℝ)..L, Kk κ L x * exp (-κ * x) ≤ ∫ x in (0 : ℝ)..L, sin x :=
      intervalIntegral.integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => by
          have hK0 : 0 ≤ Kk κ L x := by
            rcases eq_or_lt_of_le hx.1 with h | h
            · rw [← h, Kk_zero]
            rcases eq_or_lt_of_le hx.2 with h' | h'
            · rw [h', Kk_self κ hS.ne']
            exact (Kk_pos κ hL hLπ ⟨h, h'⟩).le
          have hKs := Kk_le_sin κ hL hLπ.le hx.1 hx.2
          have he : exp (-κ * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hx.1])
          have he0 := exp_pos (-κ * x)
          nlinarith
    rw [integral_sin, cos_zero] at h1
    linarith
  have hI20 : 0 ≤ ∫ x in (0 : ℝ)..L, Kk κ L x * exp (-κ * x) :=
    intervalIntegral.integral_nonneg hL.le fun x hx => by
      have hK0 : 0 ≤ Kk κ L x := by
        rcases eq_or_lt_of_le hx.1 with h | h
        · rw [← h, Kk_zero]
        rcases eq_or_lt_of_le hx.2 with h' | h'
        · rw [h', Kk_self κ hS.ne']
        exact (Kk_pos κ hL hLπ ⟨h, h'⟩).le
      exact mul_nonneg hK0 (exp_pos _).le
  set I1 := ∫ x in (0 : ℝ)..L, Kk κ L x * R x
  set I2 := ∫ x in (0 : ℝ)..L, Kk κ L x * exp (-κ * x)
  have hs2 : 0 < s ^ 2 := by positivity
  have hdp : dp < 0 := by
    -- `-dp (2 s² - I2) = 2 I1`
    have e2 : -dp * (2 * s ^ 2 - I2) = 2 * I1 := by
      field_simp at hadj
      linear_combination -hadj
    have hpos : 0 < 2 * s ^ 2 - I2 := by linarith
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith : -dp ≤ 0) hpos.le
    linarith
  refine ⟨hdp, ?_⟩
  refine endpoint_signs hL hLπ.le (by fun_prop) hy (fun x hx => ?_) hsine
  have := hR x ⟨hx.1.le, hx.2.le⟩
  have : 0 < -(exp (-κ * x) * dp) := by
    have := mul_neg_of_pos_of_neg (exp_pos (-κ * x)) hdp; linarith
  apply div_pos _ hs2
  linarith

end AngledSofa.FiveSofa.L1621

namespace AngledSofa.FiveSofa.L1621

open Real Set intervalIntegral AngledSofa.FiveSofa.Moments

/-! ## The initial and final responses `W^k`, `P^k` -/

/-- The final response `P^k(t) = e^{κ(L-t)} ⟨1_{x<t}⟩_k = e^{κ(L-t)} S(t)/S(L)` (Section 16.1.2). -/
def Pk (κ L t : ℝ) : ℝ := exp (κ * (L - t)) * Sk κ t / Sk κ L

/-- The initial response `W^k(t) = e^{-κt} ⟨1_{x>t}⟩_k = e^{-κt} (S(L) - S(t))/S(L)`
(Section 16.1.2). -/
def Wk (κ L t : ℝ) : ℝ := exp (-κ * t) * (Sk κ L - Sk κ t) / Sk κ L

theorem hasDerivAt_Pk (κ L t : ℝ) :
    HasDerivAt (Pk κ L) (-κ * Pk κ L t + exp (κ * L) / Sk κ L * sin t) t := by
  have h1 : HasDerivAt (fun t => exp (κ * (L - t))) (exp (κ * (L - t)) * (κ * (0 - 1))) t :=
    (((hasDerivAt_const t L).sub (hasDerivAt_id t)).const_mul κ).exp
  refine ((h1.mul (hasDerivAt_Sk κ t)).div_const (Sk κ L)).congr_deriv ?_
  have e : exp (κ * (L - t)) * exp (κ * t) = exp (κ * L) := by rw [← exp_add]; ring_nf
  simp only [Pk]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (sin t * (Sk κ L)⁻¹) * e

theorem hasDerivAt_Wk (κ L t : ℝ) :
    HasDerivAt (Wk κ L) (-κ * Wk κ L t - sin t / Sk κ L) t := by
  have h1 : HasDerivAt (fun t => exp (-κ * t)) (exp (-κ * t) * (-κ * 1)) t :=
    ((hasDerivAt_id t).const_mul (-κ)).exp
  refine ((h1.mul ((hasDerivAt_const t (Sk κ L)).sub (hasDerivAt_Sk κ t))).div_const
    (Sk κ L)).congr_deriv ?_
  have e : exp (-κ * t) * exp (κ * t) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  simp only [Wk, Pi.sub_apply]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(sin t) * (Sk κ L)⁻¹) * e

theorem Pk_self (κ : ℝ) {L : ℝ} (hS : Sk κ L ≠ 0) : Pk κ L L = 1 := by
  simp [Pk, hS]

theorem Pk_zero (κ L : ℝ) : Pk κ L 0 = 0 := by simp [Pk, Sk_zero]

theorem Wk_self (κ L : ℝ) : Wk κ L L = 0 := by simp [Wk]

theorem Wk_zero (κ : ℝ) {L : ℝ} (hS : Sk κ L ≠ 0) : Wk κ L 0 = 1 := by
  simp [Wk, Sk_zero, hS]

/-- **The final response** (Section 16.1.2): `y(L) = ∫₀^L P^k F`. -/
theorem final_response {κ L : ℝ} (hS : Sk κ L ≠ 0) {y F : ℝ → ℝ}
    (hyc : Continuous y) (hFc : Continuous F) (hy : ∀ x, HasDerivAt y (κ * y x + F x) x)
    (hsine : ∫ x in (0 : ℝ)..L, y x * sin x = 0) :
    ∫ x in (0 : ℝ)..L, Pk κ L x * F x = y L := by
  have hPc : Continuous (Pk κ L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Pk κ L x).continuousAt
  have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x => Pk κ L x * y x)
      (exp (κ * L) / Sk κ L * (y x * sin x) + Pk κ L x * F x) x := by
    intro x _
    refine ((hasDerivAt_Pk κ L x).mul (hy x)).congr_deriv ?_
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Pk_self κ hS, Pk_zero, zero_mul, one_mul, sub_zero,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, hsine, mul_zero, zero_add] at hI
  exact hI

/-- **The initial response** (Section 16.1.2): `-y(0) = ∫₀^L W^k F`. -/
theorem initial_response {κ L : ℝ} (hS : Sk κ L ≠ 0) {y F : ℝ → ℝ}
    (hyc : Continuous y) (hFc : Continuous F) (hy : ∀ x, HasDerivAt y (κ * y x + F x) x)
    (hsine : ∫ x in (0 : ℝ)..L, y x * sin x = 0) :
    ∫ x in (0 : ℝ)..L, Wk κ L x * F x = -y 0 := by
  have hWc : Continuous (Wk κ L) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wk κ L x).continuousAt
  have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun x => Wk κ L x * y x)
      (-(1 / Sk κ L) * (y x * sin x) + Wk κ L x * F x) x := by
    intro x _
    refine ((hasDerivAt_Wk κ L x).mul (hy x)).congr_deriv ?_
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Wk_self, Wk_zero κ hS, zero_mul, one_mul, zero_sub,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, hsine, mul_zero, zero_add] at hI
  exact hI

/-- `S(t) (1 - cos L) ≤ (1 - cos t) S(L)` for `κ ≥ 0`: tilting the weight `sin x` by the
increasing factor `e^{κx}` moves mass to the right. -/
theorem Sk_tilt {κ L t : ℝ} (hκ : 0 ≤ κ) (hLπ : L ≤ π) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    Sk κ t * (1 - cos L) ≤ (1 - cos t) * Sk κ L := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => exp (κ * x) * sin x) MeasureTheory.volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) a b
  have hA : Sk κ t ≤ exp (κ * t) * (1 - cos t) := by
    have h := intervalIntegral.integral_mono_on ht0 (hi 0 t)
      ((by fun_prop : Continuous fun x => exp (κ * t) * sin x).intervalIntegrable 0 t)
      fun x hx => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [hx.2]))
        (sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (htL.trans hLπ)))
    rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero] at h
    unfold Sk; linarith
  have hB : exp (κ * t) * (cos t - cos L) ≤ Sk κ L - Sk κ t := by
    have e : Sk κ L - Sk κ t = ∫ x in t..L, exp (κ * x) * sin x :=
      intervalIntegral.integral_interval_sub_left (hi 0 L) (hi 0 t)
    have h := intervalIntegral.integral_mono_on htL
      ((by fun_prop : Continuous fun x => exp (κ * t) * sin x).intervalIntegrable t L) (hi t L)
      fun x hx => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [hx.1]))
        (sin_nonneg_of_nonneg_of_le_pi (ht0.trans hx.1) (hx.2.trans hLπ))
    rw [intervalIntegral.integral_const_mul, integral_sin] at h
    rw [e]; linarith
  have hc1 : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
  have hc2 : 0 ≤ cos t - cos L :=
    sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi ht0 hLπ htL)
  have k1 := mul_le_mul_of_nonneg_right hA hc2
  have k2 := mul_le_mul_of_nonneg_left hB hc1
  nlinarith

/-- **`W^k ≥ e^{-κt} W_L`** (Section 16.1.2, by tilting the indicator `1_{x>t}`). -/
theorem Wk_ge {κ L t : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (hLπ : L ≤ π) (ht0 : 0 ≤ t)
    (htL : t ≤ L) : exp (-κ * t) * WL L t ≤ Wk κ L t := by
  have hS := Sk_pos κ hL hLπ
  have hc := one_sub_cos_pos hL hLπ
  have h := Sk_tilt hκ hLπ ht0 htL
  simp only [Wk, WL]
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [div_le_div_iff₀ hc hS]
  nlinarith

/-- **`P^k ≥ 1 - W_L`** (Section 16.1.2, tilting the weight toward larger `x`). With
`Γ(t) = e^{κL} S(t)(1 - cos L) - e^{κt}(1 - cos t) S(L)`, `Γ(0) = Γ(L) = 0` and
`Γ' = 2 e^{κt} sin(t/2) (α cos(t/2) - β sin(t/2))` changes sign at most once, from `+` to `-`. -/
theorem Pk_ge {κ L t : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (hLπ : L < π) (ht0 : 0 ≤ t)
    (htL : t ≤ L) : 1 - WL L t ≤ Pk κ L t := by
  have hS := Sk_pos κ hL hLπ.le
  have hc := one_sub_cos_pos hL hLπ.le
  set α := exp (κ * L) * (1 - cos L) - Sk κ L with hα
  set β := κ * Sk κ L with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hκ hS.le
  set Γ : ℝ → ℝ := fun t => exp (κ * L) * Sk κ t * (1 - cos L) - exp (κ * t) * (1 - cos t) * Sk κ L
    with hΓ
  have hΓd : ∀ x, HasDerivAt Γ
      (2 * exp (κ * x) * sin (x / 2) * (α * cos (x / 2) - β * sin (x / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t => exp (κ * t)) (exp (κ * x) * (κ * 1)) x :=
      ((hasDerivAt_id x).const_mul κ).exp
    have h2 := ((((hasDerivAt_Sk κ x).const_mul (exp (κ * L))).mul_const (1 - cos L)).sub
      ((h1.mul ((hasDerivAt_const x 1).sub (hasDerivAt_cos x))).mul_const (Sk κ L)))
    refine h2.congr_deriv ?_
    have e1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
      rw [← sin_two_mul]; ring_nf
    have e2 : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
      have h := cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      have := sin_sq_add_cos_sq (x / 2); nlinarith
    have e3 : exp (κ * L) * exp (κ * x) = exp (κ * x) * exp (κ * L) := mul_comm _ _
    rw [hα, hβ]
    simp only [Pi.sub_apply]
    rw [e1, e2]
    ring
  have hΓ0 : Γ 0 = 0 := by simp [hΓ, Sk_zero]
  have hΓL : Γ L = 0 := by simp only [hΓ]; ring
  have hint : ∀ a b, ∫ x in a..b,
      2 * exp (κ * x) * sin (x / 2) * (α * cos (x / 2) - β * sin (x / 2)) = Γ b - Γ a :=
    fun a b => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΓd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  -- the sign identity for `ρ(h) = α cos h - β sin h`
  have hρ : ∀ h h₀ : ℝ, cos h₀ * (α * cos h - β * sin h) =
      cos h * (α * cos h₀ - β * sin h₀) - β * sin (h - h₀) := by
    intro h h₀; rw [sin_sub]; ring
  have hΓt : 0 ≤ Γ t := by
    rcases eq_or_lt_of_le ht0 with e | ht0'
    · rw [← e, hΓ0]
    rcases eq_or_lt_of_le htL with e | htL'
    · rw [e, hΓL]
    by_contra hneg
    push Not at hneg
    have hcos0 : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rcases le_or_gt (α * cos (t / 2) - β * sin (t / 2)) 0 with hc0 | hc0
    · have hle : ∫ x in t..L, -(2 * exp (κ * x) * sin (x / 2) *
          (α * cos (x / 2) - β * sin (x / 2))) ≥ 0 := by
        refine intervalIntegral.integral_nonneg htL'.le fun x hx => ?_
        have hsx : 0 ≤ sin (x / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2])
        have hcx : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hd : 0 ≤ sin (x / 2 - t / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2])
        have e := hρ (x / 2) (t / 2)
        have h1 : cos (t / 2) * (α * cos (x / 2) - β * sin (x / 2)) ≤ 0 := by
          rw [e]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hcx.le hc0, mul_nonneg hβ0 hd]
        have h2 : α * cos (x / 2) - β * sin (x / 2) ≤ 0 := by
          by_contra h2; push Not at h2; nlinarith
        have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * exp (κ * x)) hsx)
          (by linarith : 0 ≤ -(α * cos (x / 2) - β * sin (x / 2)))
        linarith
      rw [intervalIntegral.integral_neg, hint, hΓL] at hle
      linarith
    · have hge : 0 ≤ ∫ x in (0 : ℝ)..t,
          2 * exp (κ * x) * sin (x / 2) * (α * cos (x / 2) - β * sin (x / 2)) := by
        refine intervalIntegral.integral_nonneg ht0 fun x hx => ?_
        have hsx : 0 ≤ sin (x / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2])
        have hcx : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hd : sin (x / 2 - t / 2) ≤ 0 := by
          have := sin_nonneg_of_nonneg_of_le_pi (x := t / 2 - x / 2) (by linarith [hx.2])
            (by linarith [hx.1])
          rw [show x / 2 - t / 2 = -(t / 2 - x / 2) by ring, sin_neg]; linarith
        have e := hρ (x / 2) (t / 2)
        have h1 : 0 < cos (t / 2) * (α * cos (x / 2) - β * sin (x / 2)) := by
          rw [e]; nlinarith [mul_pos hcx hc0, mul_nonpos_of_nonneg_of_nonpos hβ0 hd]
        have h2 : 0 < α * cos (x / 2) - β * sin (x / 2) := by
          by_contra h2; push Not at h2; nlinarith
        positivity
      rw [hint, hΓ0] at hge
      linarith
  -- conclude
  have hden : 0 < exp (κ * t) * (1 - cos L) * Sk κ L := by positivity
  have e : Pk κ L t - (1 - WL L t) = Γ t / (exp (κ * t) * (1 - cos L) * Sk κ L) := by
    simp only [Pk, WL, hΓ]
    have he : exp (κ * (L - t)) * exp (κ * t) = exp (κ * L) := by rw [← exp_add]; ring_nf
    field_simp
    rw [← he]
    ring
  have : 0 ≤ Pk κ L t - (1 - WL L t) := by rw [e]; exact div_nonneg hΓt hden.le
  linarith

end AngledSofa.FiveSofa.L1621
