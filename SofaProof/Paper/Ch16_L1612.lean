import SofaProof.Paper.Ch16_L1611

/-!
# Lemma 16.1.2 (Bounds before imposing the junction), as printed

For `0 < L ≤ H_max` and `0 ≤ d ≤ L` (in the setting of Section 16.1: `θ ∈ [π/2, θ₂]`,
`a = −cos θ`, `s = sin θ`, `k = a/s`, `p = s u`, `H_∗ = θ/2`, `H_max = θ₂/2`), every solution of
the moment equations at prescribed lengths (`L1611.MomentSol`; it exists and is unique by
Lemma 16.1.1) satisfies (16.1.2):

* `0 < p ≤ u ≤ k_L/(1 + a) < 1/6`, `1 < v < 5/3`, `2/3 < V < 1`;
* `X' > 0` on `[0, L]`, and `Y' < 0` on both sides of the cut: `Y₁' < 0` on `[0, d]` and
  `Y₂' < 0` on `[d, L]`;
* for the phase angle and length `(Φ, λ)` of (16.4), `A = 1/2 + a + p/r`, `B = (1 + v)/r − a p`,
  `A cos Φ − B sin Φ = 1/2`, `s λ = A sin Φ + B cos Φ`, `0 ≤ Φ < π/2` (they exist and are
  unique): `2 ≤ λ < 11/4`, `(4/11)(k + p) ≤ sin Φ ≤ Φ ≤ (k + p)/2 < 1/4` and `H_∗ − Φ < 5/6`.

We also record the identity (16.10) `λ² = (1 + v)² + a/(1 − a) + (1 − 2 a v) u + u²`, the
half-angle formula `tan(Φ/2) = (A − 1/2)/(B + s λ)` and `λ ≤ 8/3 + p`.

## Main results

* `L1612.setup_of`: a solution at `L ≤ H_max` is a `Moments.MomentSetup` (with `u > 0` from
  Lemma 16.1.1).
* `L1612.deriv_signs`: `X' > 0`, `Y₁' < 0`, `Y₂' < 0`.
* `L1612.phase_bounds`, `L1612.phase_exists`, `L1612.phase_unique`: the phase part.
* `L1612.lemma_16_1_2`: **Lemma 16.1.2**.
-/

noncomputable section

namespace AngledSofa.Paper.L1612

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.Paper.L1622 AngledSofa.Paper.L1611

/-- `A = 1/2 + a + p/r = 1/2 + a + s² u` of (16.4). -/
def phaseA (a s u : ℝ) : ℝ := 1 / 2 + a + s ^ 2 * u

/-- `B = (1 + v)/r − a p = s (1 + v) − a s u` of (16.4). -/
def phaseB (a s u v : ℝ) : ℝ := s * (1 + v) - a * s * u

/-- The phase equations (16.4) for `(Φ, λ)` with `0 ≤ Φ < π/2`. -/
def PhaseEq (a s u v Φ lam : ℝ) : Prop :=
  0 ≤ Φ ∧ Φ < π / 2 ∧ phaseA a s u * cos Φ - phaseB a s u v * sin Φ = 1 / 2 ∧
    s * lam = phaseA a s u * sin Φ + phaseB a s u v * cos Φ

/-- A solution of the moment equations at `0 < L ≤ H_max`, `0 ≤ d ≤ L` is a
`Moments.MomentSetup`. -/
theorem setup_of {θ L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h0 : π / 2 ≤ θ) (h1 : θ ≤ θ₂) (hL0 : 0 < L)
    (hL : L ≤ θ₂ / 2) (hd0 : 0 ≤ d) (hdL : d ≤ L)
    (hm : MomentSol (-cos θ) (sin θ) L d u X Y₁ Y₂) :
    MomentSetup (-cos θ) (sin θ) L d u X Y₁ Y₂ := by
  have hθ₂ : 0 < θ₂ := by linarith [pi_pos]
  have hW := prmW_of h0 h1 hL0 (by linarith) hd0 (le_min hdL (hdL.trans hL))
  exact
    { s_pos := hW.s_pos, sa := hW.sa, a_nonneg := hW.a_nonneg, a_lt := hW.a_lt, L_pos := hL0
      L_le := le_966_of hL0 hL, d_nonneg := hd0, d_le := hdL, u_pos := hW.u_pos hm
      X_zero := hm.X_zero, hX := hm.hX, hY₁ := hm.hY₁, hY₂ := hm.hY₂, junction := hm.junction
      sine := hm.sine, cosine := hm.cosine }

section Setup

variable {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂)
include h

/-- `a X < 1` on `[0, L]`, so `X' = (1 − a X)/s > 0`. -/
theorem aX_lt {x : ℝ} (hx : x ∈ Icc 0 L) : a * X x < 1 := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have := h.X_le hx.1
  have := h.X_nonneg hx.1
  have := h.u_lt
  have := h.a_lt
  have := h.a_nonneg
  have : x / s ≤ 1.04 := by
    rw [div_le_iff₀ hs]; nlinarith [hx.2, h.L_le]
  nlinarith

/-- **The derivative signs of (16.1.2)**: `X' > 0` on `[0, L]`; `Y₁' < 0` on `[0, d]` and
`Y₂' < 0` on `[d, L]` (both sides of the cut). -/
theorem deriv_signs :
    (∀ x ∈ Icc 0 L, 0 < (1 - a * X x) / s) ∧
    (∀ x ∈ Icc 0 d, (a * Y₁ x - (1 + X x) / 2) / s < 0) ∧
    (∀ x ∈ Icc d L, (a * Y₂ x - 1) / s < 0) := by
  have hs := h.s_pos
  set k := a / s with hk
  have h1 : ∀ x, HasDerivAt (fun x => exp (-k * x)) (exp (-k * x) * (-k)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-k)).exp
  have hav := h.two_av_lt
  have hF : ∀ x, HasDerivAt (fun x => exp (-k * x) * (a * Y₁ x - (1 + X x) / 2))
      (-(exp (-k * x) * ((1 - a * X x) / s) / 2)) x := fun x => by
    refine ((h1 x).mul ((((h.hY₁ x).const_mul a).sub
      (((h.hX x).const_add 1).div_const 2)))).congr_deriv ?_
    rw [hk]; simp only [Pi.sub_apply]; field_simp; ring
  have hFanti : AntitoneOn (fun x => exp (-k * x) * (a * Y₁ x - (1 + X x) / 2)) (Icc 0 d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 d)
      (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt))
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hF x).deriv]
    have hX1 := aX_lt h ⟨hx.1.le, hx.2.le.trans h.d_le⟩
    have := exp_pos (-k * x)
    have : 0 ≤ exp (-k * x) * ((1 - a * X x) / s) :=
      mul_nonneg this.le (div_nonneg (by linarith) hs.le)
    linarith
  have hE₁ : ∀ x ∈ Icc 0 d, a * Y₁ x - (1 + X x) / 2 < 0 := by
    intro x hx
    have := hFanti ⟨le_rfl, h.d_nonneg⟩ hx hx.1
    simp only [mul_zero, exp_zero, one_mul, h.X_zero] at this
    have hneg : exp (-k * x) * (a * Y₁ x - (1 + X x) / 2) < 0 := by linarith
    exact neg_of_mul_neg_right hneg (exp_pos _).le
  have hA : StrictAntiOn Y₁ (Icc 0 d) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 d) h.contY₁.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(h.hY₁ x).deriv]
    exact div_neg_of_neg_of_pos (hE₁ x ⟨hx.1.le, hx.2.le⟩) hs
  have hE₂d : a * Y₂ d - 1 < 0 := by
    rw [← h.junction]
    have hle : Y₁ d ≤ Y₁ 0 :=
      hA.antitoneOn ⟨le_rfl, h.d_nonneg⟩ ⟨h.d_nonneg, le_rfl⟩ h.d_nonneg
    have := h.a_nonneg
    have := h.u_lt
    nlinarith
  have hG : ∀ x, HasDerivAt (fun x => exp (-k * x) * (a * Y₂ x - 1)) 0 x := fun x => by
    refine ((h1 x).mul (((h.hY₂ x).const_mul a).sub_const 1)).congr_deriv ?_
    rw [hk]; field_simp; ring
  have hGc : ∀ x, exp (-k * x) * (a * Y₂ x - 1) = exp (-k * d) * (a * Y₂ d - 1) := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hG y).differentiableAt) (fun y => (hG y).deriv) x d
  have hE₂ : ∀ x, a * Y₂ x - 1 < 0 := by
    intro x
    have : exp (-k * x) * (a * Y₂ x - 1) < 0 := by
      rw [hGc x]; exact mul_neg_of_pos_of_neg (exp_pos _) hE₂d
    exact neg_of_mul_neg_right this (exp_pos _).le
  refine ⟨fun x hx => div_pos (by linarith [aX_lt h hx]) hs,
    fun x hx => div_neg_of_neg_of_pos (hE₁ x hx) hs,
    fun x _ => div_neg_of_neg_of_pos (hE₂ x) hs⟩

/-- `p = s u ≤ (v − 1) sin L`, from the cosine moment and the decrease of `Y`. -/
theorem p_le : s * u ≤ (Y₁ 0 - 1) * sin L := by
  have hL := h.L_lt
  have hY : ∀ x ∈ Icc 0 L, pw d Y₁ Y₂ x ≤ Y₁ 0 := fun x hx => by
    have := h.Y_anti.antitoneOn ⟨le_rfl, h.L_pos.le⟩ hx hx.1
    simpa [pw, h.d_nonneg] using this
  have hc : Continuous fun x => (pw d Y₁ Y₂ x - 1) * cos x := by
    have := h.cont_pw; fun_prop
  have := integral_mono_on (μ := MeasureTheory.volume) h.L_pos.le (hc.intervalIntegrable 0 L)
    ((by fun_prop : Continuous fun x => (Y₁ 0 - 1) * cos x).intervalIntegrable 0 L)
    fun x hx => mul_le_mul_of_nonneg_right (by linarith [hY x hx])
      (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩)
  rw [h.cosine, integral_const_mul, integral_cos, sin_zero, sub_zero] at this
  exact this

end Setup

/-! ### The phase angle -/

/-- **Existence of `(Φ, λ)`**: for `A ≥ 1/2`, `B > 0`, `s > 0` the phase equations have a solution
with `0 ≤ Φ < π/2`, namely `Φ = 2 arctan((A − 1/2)/(B + R))`, `R = √(A² + B² − 1/4)`. -/
theorem phase_exists {A B s : ℝ} (hA : 1 / 2 ≤ A) (hB : 0 < B) (hs : 0 < s) :
    ∃ Φ lam, 0 ≤ Φ ∧ Φ < π / 2 ∧ A * cos Φ - B * sin Φ = 1 / 2 ∧
      s * lam = A * sin Φ + B * cos Φ := by
  set R := √(A ^ 2 + B ^ 2 - 1 / 4) with hR
  have hR2 : R ^ 2 = A ^ 2 + B ^ 2 - 1 / 4 := sq_sqrt (by nlinarith)
  have hR0 : 0 ≤ R := sqrt_nonneg _
  have hC : A - 1 / 2 ≤ R := by nlinarith
  set q := (A - 1 / 2) / (B + R) with hq
  have hBR : 0 < B + R := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hBR.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hBR]; linarith
  have hqe : q * (B + R) = A - 1 / 2 := by rw [hq]; field_simp
  have hquad : (A + 1 / 2) * q ^ 2 + 2 * B * q - (A - 1 / 2) = 0 := by
    have : ((A + 1 / 2) * q ^ 2 + 2 * B * q - (A - 1 / 2)) * (B + R) ^ 2 = 0 := by
      have e : ((A + 1 / 2) * q ^ 2 + 2 * B * q - (A - 1 / 2)) * (B + R) ^ 2 =
          (A + 1 / 2) * (q * (B + R)) ^ 2 + 2 * B * (q * (B + R)) * (B + R) -
            (A - 1 / 2) * (B + R) ^ 2 := by ring
      rw [e, hqe]
      linear_combination (-(A - 1 / 2)) * hR2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hBR.ne')
  set t := arctan q with ht
  have hct : cos t = 1 / √(1 + q ^ 2) := cos_arctan q
  have hst : sin t = q / √(1 + q ^ 2) := sin_arctan q
  have hsq : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := sq_sqrt (by positivity)
  have hsq0 : 0 < √(1 + q ^ 2) := sqrt_pos.mpr (by positivity)
  have hcos2 : cos (2 * t) = (1 - q ^ 2) / (1 + q ^ 2) := by
    rw [cos_two_mul, hct, div_pow, hsq]; field_simp; ring
  have hsin2 : sin (2 * t) = 2 * q / (1 + q ^ 2) := by
    rw [sin_two_mul, hct, hst]; field_simp; rw [hsq]
  refine ⟨2 * t, (A * sin (2 * t) + B * cos (2 * t)) / s, ?_, ?_, ?_, ?_⟩
  · have := arctan_nonneg.mpr hq0; linarith
  · have := arctan_lt_arctan_iff.mpr hq1
    rw [arctan_one] at this; linarith
  · rw [hcos2, hsin2]
    field_simp
    linear_combination (-2) * hquad
  · field_simp

/-- **Uniqueness of `(Φ, λ)`**: `Φ ↦ A cos Φ − B sin Φ` decreases strictly on `[0, π/2]`. -/
theorem phase_unique {A B s Φ₁ Φ₂ l₁ l₂ : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s)
    (h₁ : 0 ≤ Φ₁ ∧ Φ₁ < π / 2 ∧ A * cos Φ₁ - B * sin Φ₁ = 1 / 2 ∧
      s * l₁ = A * sin Φ₁ + B * cos Φ₁)
    (h₂ : 0 ≤ Φ₂ ∧ Φ₂ < π / 2 ∧ A * cos Φ₂ - B * sin Φ₂ = 1 / 2 ∧
      s * l₂ = A * sin Φ₂ + B * cos Φ₂) :
    Φ₁ = Φ₂ ∧ l₁ = l₂ := by
  have key : ∀ x y : ℝ, 0 ≤ x → y < π / 2 → x < y →
      A * cos y - B * sin y < A * cos x - B * sin x := by
    intro x y hx hy hxy
    have hc := cos_lt_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) hxy
    have hs' := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hy.le hxy
    nlinarith
  have hΦ : Φ₁ = Φ₂ := by
    rcases lt_trichotomy Φ₁ Φ₂ with h | h | h
    · have := key _ _ h₁.1 h₂.2.1 h; linarith [h₁.2.2.1, h₂.2.2.1]
    · exact h
    · have := key _ _ h₂.1 h₁.2.1 h; linarith [h₁.2.2.1, h₂.2.2.1]
  refine ⟨hΦ, ?_⟩
  have e := h₁.2.2.2
  rw [hΦ, ← h₂.2.2.2] at e
  exact mul_left_cancel₀ hs.ne' e

/-- The `p₀ = (1 − a)/s` estimate `(1 + v)² + a/(1 − a) ≤ (8/3)²`. -/
theorem sq_bound {a s L v : ℝ} (hs : 0 < s) (hsa : s ^ 2 + a ^ 2 = 1) (ha0 : 0 ≤ a)
    (ha : a < 7 / 20) (hL : L < 1) (hL0 : 0 < L) (hv1 : 1 < v)
    (hvs : v - 1 ≤ 2 / 3 * L * ((1 - a) / s)) :
    (1 + v) ^ 2 + a / (1 - a) ≤ 64 / 9 := by
  set p := (1 - a) / s with hpdef
  have hp1 : p ≤ 1 := by
    rw [hpdef, div_le_one hs]
    have h2 : (1 - a) ^ 2 ≤ s ^ 2 := by nlinarith only [hsa, ha0, ha]
    nlinarith only [h2, show 0 < 1 - a + s by linarith]
  have hpsq : p ^ 2 * (1 + a) = 1 - a := by
    rw [hpdef, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hs.ne')]
    linear_combination (-(1 - a)) * hsa
  have hppos : 0 < p := div_pos (by linarith) hs
  have hp0 : 0.69 ≤ p := by
    by_contra hn
    push Not at hn
    have : p ^ 2 < 0.69 ^ 2 := by nlinarith only [hn, hppos]
    nlinarith only [this, hpsq, ha, ha0]
  have hap : a / (1 - a) = (1 - p ^ 2) / (2 * p ^ 2) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]
    linear_combination hpsq
  have hLp : L * p ≤ p := mul_le_of_le_one_left hppos.le hL.le
  have h1 : 1 + v ≤ 2 + 2 / 3 * p := by nlinarith only [hvs, hLp]
  have h2 : (1 + v) ^ 2 ≤ (2 + 2 / 3 * p) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h4 : (1 - p ^ 2) / (2 * p ^ 2) ≤ 64 / 9 - (2 + 2 / 3 * p) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hp3 : 0 ≤ p ^ 3 := by positivity
    have hq : 0 ≤ 8 * p ^ 3 + 56 * p ^ 2 - 9 * p - 9 := by
      nlinarith only [hp0, hp3, mul_self_nonneg (p - 0.69)]
    have : 0 ≤ (1 - p) * (8 * p ^ 3 + 56 * p ^ 2 - 9 * p - 9) := mul_nonneg (by linarith) hq
    nlinarith only [this]
  rw [hap]; linarith

/-- **The phase bounds of (16.1.2)**, in the variables `a, s, L, u, v`. The hypotheses are the
earlier items of (16.1.2) together with `s² + a² = 1`, `0 ≤ a < 7/20`, `L < 1`, `p ≤ v − 1` and
`u < 1/(6(1 + a))` (from `u ≤ k_L/(1 + a)`, `k_L < 1/6`). -/
theorem phase_bounds {a s L u v Φ lam : ℝ} (hs : 0 < s) (hsa : s ^ 2 + a ^ 2 = 1) (ha0 : 0 ≤ a)
    (ha : a < 7 / 20) (hL0 : 0 < L) (hL : L < 1) (hu0 : 0 < u) (hu : u < 1 / (6 * (1 + a)))
    (hv1 : 1 < v) (hvs : v - 1 ≤ 2 / 3 * L * ((1 - a) / s)) (hp : s * u ≤ v - 1)
    (hΦ : PhaseEq a s u v Φ lam) :
    lam ^ 2 = (1 + v) ^ 2 + a / (1 - a) + (1 - 2 * a * v) * u + u ^ 2 ∧
    tan (Φ / 2) = (phaseA a s u - 1 / 2) / (phaseB a s u v + s * lam) ∧
    2 ≤ lam ∧ lam < 11 / 4 ∧ lam ≤ 8 / 3 + s * u ∧
    4 / 11 * (a / s + s * u) ≤ sin Φ ∧ 3 / 8 * (a / s) ≤ sin Φ ∧ sin Φ ≤ Φ ∧
    Φ ≤ (a / s + s * u) / 2 ∧ (a / s + s * u) / 2 < 1 / 4 := by
  obtain ⟨hΦ0, hΦ1, e1, e2⟩ := hΦ
  set A := phaseA a s u with hA
  set B := phaseB a s u v with hB
  set c := cos Φ with hc
  set σ := sin Φ with hσ
  have hsg : 0.93 ≤ s := by nlinarith only [hsa, ha, ha0, hs]
  have hs1 : s ≤ 1 := by nlinarith only [hsa, hs, sq_nonneg a]
  have hc0 : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hΦ1⟩
  have hc1 : c ≤ 1 := cos_le_one Φ
  have hσ0 : 0 ≤ σ := sin_nonneg_of_nonneg_of_le_pi hΦ0 (by linarith [pi_pos])
  have hpy : σ ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq Φ
  have hsu : 0 < s * u := mul_pos hs hu0
  have hAe : A = 1 / 2 + a + s * (s * u) := by rw [hA, phaseA]; ring
  have hBe : B = s * (1 + v) - a * (s * u) := by rw [hB, phaseB]; ring
  have hA2 : 1 / 2 < A := by
    rw [hAe]; have := mul_pos hs hsu; linarith
  -- `B ≥ 2 s`
  have hB2 : 2 * s ≤ B := by
    have h1 : a * (s * u) ≤ a * (v - 1) := mul_le_mul_of_nonneg_left hp ha0
    have h2 : a * (v - 1) ≤ s * (v - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hBe]; linarith
  have hBpos : 0 < B := by linarith
  -- `(sλ)² = A² + B² − 1/4`
  have hsl : (s * lam) ^ 2 = A ^ 2 + B ^ 2 - 1 / 4 := by
    rw [e2]; linear_combination (A ^ 2 + B ^ 2) * hpy - (A * c - B * σ + 1 / 2) * e1
  have hslpos : 0 < s * lam := by
    rw [e2]
    have := mul_pos hBpos hc0
    have := mul_nonneg (by linarith : (0:ℝ) ≤ A) hσ0
    linarith
  have hlam0 : 0 < lam := pos_of_mul_pos_right hslpos hs.le
  have hslB : B ≤ s * lam := by nlinarith only [hsl, hslpos, hBpos, hA2]
  have hlam2 : 2 ≤ lam := le_of_mul_le_mul_left (by linarith : s * 2 ≤ s * lam) hs
  -- (16.10)
  have hid : lam ^ 2 = (1 + v) ^ 2 + a / (1 - a) + (1 - 2 * a * v) * u + u ^ 2 := by
    have h1a : (1 - a) ≠ 0 := by linarith
    have hs2 : s ^ 2 = (1 - a) * (1 + a) := by linear_combination hsa
    have hq : a / (1 - a) * s ^ 2 = a * (1 + a) := by
      rw [hs2]; field_simp
    have e3 : s ^ 2 * lam ^ 2 = (1 / 2 + a + s ^ 2 * u) ^ 2 + (s * (1 + v) - a * s * u) ^ 2
        - 1 / 4 := by
      rw [← mul_pow, hsl, hA, hB, phaseA, phaseB]
    have : s ^ 2 * lam ^ 2 =
        s ^ 2 * ((1 + v) ^ 2 + a / (1 - a) + (1 - 2 * a * v) * u + u ^ 2) := by
      linear_combination e3 - hq + (s ^ 2 * u ^ 2) * hsa
    exact mul_left_cancel₀ (pow_ne_zero 2 hs.ne') this
  have hsq := sq_bound hs hsa ha0 ha hL hL0 hv1 hvs
  have h3 : (1 - 2 * a * v) * u ≤ u := by
    have : 0 ≤ 2 * a * v * u := by have := hv1; positivity
    have e : (1 - 2 * a * v) * u = u - 2 * a * v * u := by ring
    linarith
  have hu6 : u < 1 / 6 := by
    have : 1 / (6 * (1 + a)) ≤ 1 / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hlamsq : lam ^ 2 ≤ 64 / 9 + u + u ^ 2 := by rw [hid]; linarith
  have hu2 : u ^ 2 < 1 / 36 := by nlinarith only [hu0, hu6]
  have hlam_lt : lam < 11 / 4 := by nlinarith only [hlamsq, hu6, hu2, hlam0]
  have hlam_le : lam ≤ 8 / 3 + s * u := by
    have q1 : 0 ≤ u * (16 * s / 3 - 1 - u) := mul_nonneg hu0.le (by linarith)
    have q2 : 0 ≤ (s * u) ^ 2 := sq_nonneg _
    have : lam ^ 2 ≤ (8 / 3 + s * u) ^ 2 := by nlinarith only [hlamsq, q1, q2]
    nlinarith only [this, hlam0, hsu]
  -- `C ≤ sλ sin Φ` with `C = A − 1/2 = s (k + p)`
  have hCσ : (s * lam) * σ - (A - 1 / 2) = (1 - c) / 2 := by
    rw [e2]; linear_combination A * hpy - c * e1
  have hkp : a / s + s * u = (A - 1 / 2) / s := by
    rw [hAe]; field_simp; ring
  have hlσ : a / s + s * u ≤ lam * σ := by
    rw [hkp, div_le_iff₀ hs]
    nlinarith only [hCσ, hc1]
  have hk0 : 0 ≤ a / s := div_nonneg ha0 hs.le
  have hσ1 : 4 / 11 * (a / s + s * u) ≤ σ := by
    have := mul_le_mul_of_nonneg_right hlam_lt.le hσ0
    linarith
  have hk1 : a / s ≤ 8 / 3 := by rw [div_le_iff₀ hs]; linarith
  have hσ2 : 3 / 8 * (a / s) ≤ σ := by
    by_contra hn
    push Not at hn
    have hh := mul_le_mul_of_nonneg_right hlam_le hσ0
    have q1 := mul_lt_mul_of_pos_left hn (by linarith : (0:ℝ) < 8 / 3 + s * u)
    have q2 : 3 / 8 * (a / s) * (s * u) ≤ s * u :=
      mul_le_of_le_one_left hsu.le (by linarith)
    nlinarith only [hh, q1, q2, hlσ]
  -- the half angle
  set t := Φ / 2 with ht
  have hΦt : Φ = 2 * t := by rw [ht]; ring
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < π / 2 := by linarith [pi_pos]
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht1⟩
  have hpyt := sin_sq_add_cos_sq t
  have hcΦ : c = 2 * cos t ^ 2 - 1 := by rw [hc, hΦt, cos_two_mul]
  have hσΦ : σ = 2 * sin t * cos t := by rw [hσ, hΦt, sin_two_mul]
  have hE : sin t * (B + s * lam) = (A - 1 / 2) * cos t := by
    rw [e2]
    rw [hcΦ, hσΦ] at e1 ⊢
    linear_combination (-cos t) * e1 + (2 * A * cos t) * hpyt
  have hBl : 0 < B + s * lam := by linarith
  have htan : tan t = (A - 1 / 2) / (B + s * lam) := by
    rw [tan_eq_sin_div_cos, div_eq_div_iff hct.ne' hBl.ne']
    linarith
  have htan_le : tan t ≤ (a / s + s * u) / 4 := by
    rw [htan, hkp, div_div, div_le_div_iff₀ hBl (by positivity)]
    have := mul_le_mul_of_nonneg_left (by linarith : s * 4 ≤ B + s * lam)
      (by linarith : (0:ℝ) ≤ A - 1 / 2)
    linarith
  have htle := le_tan ht0 ht1
  have hkp2 : a / s + s * u < 1 / 2 := by
    have h6 : u * (6 * (1 + a)) < 1 := by rwa [lt_div_iff₀ (by linarith)] at hu
    have hs2 : s ^ 2 = (1 - a) * (1 + a) := by linear_combination hsa
    have h7 : 6 * s ^ 2 * u < 1 - a := by
      rw [hs2]; nlinarith only [h6, ha0, ha]
    have h8 : 1 + 5 * a < 3 * s := by nlinarith only [hsa, ha0, ha, hs, hsg]
    have : a + s * (s * u) < s / 2 := by nlinarith only [h7, h8]
    rw [show a / s + s * u = (a + s * (s * u)) / s by field_simp, div_lt_iff₀ hs]
    linarith
  exact ⟨hid, htan, hlam2, hlam_lt, hlam_le, hσ1, hσ2, sin_le hΦ0, by linarith, by linarith⟩

/-- `H_∗ − Φ < 5/6` from `sin Φ ≥ (3/8) k`, on `[π/2, θ₂]`: with `η = θ − π/2 ≤ tan η = k`,
`H_∗ − Φ ≤ π/4 + k/8 < 5/6`. -/
theorem half_sub_lt {θ Φ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ ≤ θ₂)
    (hΦ : 3 / 8 * (-cos θ / sin θ) ≤ sin Φ) (hΦ0 : 0 ≤ Φ) : θ / 2 - Φ < 5 / 6 := by
  have hθ2 : θ < 2 := h1.trans_lt θ₂_lt_two
  have hπ : θ < π := by linarith [pi_gt_three]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have ha := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0 h1
  have hsc := sin_sq_add_cos_sq θ
  set η := θ - π / 2 with hη
  have hη0 : 0 ≤ η := by linarith
  have hη1 : η < π / 2 := by linarith
  have hsη : sin η = -cos θ := by rw [hη, sin_sub_pi_div_two]
  have hcη : cos η = sin θ := by rw [hη, cos_sub_pi_div_two]
  have hk : η ≤ -cos θ / sin θ := by
    have := le_tan hη0 hη1
    rwa [tan_eq_sin_div_cos, hsη, hcη] at this
  have hsg : 0.93 ≤ sin θ := by nlinarith [cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith)]
  have hk1 : -cos θ / sin θ < 0.38 := by rw [div_lt_iff₀ hs]; nlinarith
  have := sin_le hΦ0
  have := pi_lt_d4
  linarith

/-- **Lemma 16.1.2 (Bounds before imposing the junction).** Let `π/2 ≤ θ ≤ θ₂`, `a = −cos θ`,
`s = sin θ`, `k = a/s`, `0 < L ≤ H_max = θ₂/2`, `0 ≤ d ≤ L`, and let `(u, X, Y₁, Y₂)` solve the
moment equations at prescribed lengths (`MomentSol`; such a solution exists and is unique by
Lemma 16.1.1), with `v = Y₁(0)`, `V = Y(L)`, `p = s u`. Then

* `0 < p ≤ u ≤ k_L/(1 + a) < 1/6`, `1 < v < 5/3`, `2/3 < V < 1`;
* `X' > 0` on `[0, L]`, `Y₁' < 0` on `[0, d]` and `Y₂' < 0` on `[d, L]` (both sides of a cut);
* the phase equations (16.4) have exactly one solution `(Φ, λ)` with `0 ≤ Φ < π/2`, and it
  satisfies `2 ≤ λ < 11/4`, `(4/11)(k + p) ≤ sin Φ ≤ Φ ≤ (k + p)/2 < 1/4` and
  `H_∗ − Φ < 5/6` (`H_∗ = θ/2`). -/
theorem lemma_16_1_2 {θ L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h0 : π / 2 ≤ θ) (h1 : θ ≤ θ₂)
    (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) (hd0 : 0 ≤ d) (hdL : d ≤ L)
    (hm : MomentSol (-cos θ) (sin θ) L d u X Y₁ Y₂) :
    (0 < sin θ * u ∧ sin θ * u ≤ u ∧ u ≤ kL L / (1 + -cos θ) ∧ kL L / (1 + -cos θ) < 1 / 6) ∧
    (1 < Y₁ 0 ∧ Y₁ 0 < 5 / 3) ∧ (2 / 3 < pw d Y₁ Y₂ L ∧ pw d Y₁ Y₂ L < 1) ∧
    (∀ x ∈ Icc 0 L, 0 < (1 - -cos θ * X x) / sin θ) ∧
    (∀ x ∈ Icc 0 d, (-cos θ * Y₁ x - (1 + X x) / 2) / sin θ < 0) ∧
    (∀ x ∈ Icc d L, (-cos θ * Y₂ x - 1) / sin θ < 0) ∧
    (∃ Φ lam, PhaseEq (-cos θ) (sin θ) u (Y₁ 0) Φ lam) ∧
    (∀ Φ₁ l₁ Φ₂ l₂, PhaseEq (-cos θ) (sin θ) u (Y₁ 0) Φ₁ l₁ →
      PhaseEq (-cos θ) (sin θ) u (Y₁ 0) Φ₂ l₂ → Φ₁ = Φ₂ ∧ l₁ = l₂) ∧
    ∀ Φ lam, PhaseEq (-cos θ) (sin θ) u (Y₁ 0) Φ lam →
      2 ≤ lam ∧ lam < 11 / 4 ∧
      4 / 11 * (-cos θ / sin θ + sin θ * u) ≤ sin Φ ∧ sin Φ ≤ Φ ∧
      Φ ≤ (-cos θ / sin θ + sin θ * u) / 2 ∧ (-cos θ / sin θ + sin θ * u) / 2 < 1 / 4 ∧
      θ / 2 - Φ < 5 / 6 := by
  have h := setup_of h0 h1 hL0 hL hd0 hdL hm
  have hθ₂ : 0 < θ₂ := by linarith [pi_pos]
  have hW := prmW_of h0 h1 hL0 (by linarith) hd0 (le_min hdL (hdL.trans hL))
  have hs := h.s_pos
  have hs1 := h.s_le
  have hsg := h.s_ge
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hu0 := h.u_pos
  have hL1 : L < 1 := by linarith [θ₂_lt_two]
  have hkL := kL_lt hL0 h.L_le
  have hkL0 : 0 ≤ kL L := le_trans (by positivity) (sixth_sq_le_kL hL0 h.L_le_pi)
  have hule := h.u_le
  have hkL6 : kL L / (1 + -cos θ) < 1 / 6 :=
    lt_of_le_of_lt (div_le_self hkL0 (by linarith)) hkL
  have hv1 := hW.one_lt_v hm
  have hvs := h.v_sharp
  have hp1 : (1 - -cos θ) / sin θ ≤ 1 := by rw [div_le_one hs]; nlinarith [h.sa]
  have hv53 : Y₁ 0 < 5 / 3 := by
    have : 2 / 3 * L * ((1 - -cos θ) / sin θ) < 2 / 3 := by
      have := mul_le_mul_of_nonneg_left hp1 hL0.le
      nlinarith
    linarith
  have hpL := p_le h
  have hsinL : sin L ≤ 1 := sin_le_one L
  have hp : sin θ * u ≤ Y₁ 0 - 1 := by nlinarith [sin_nonneg_of_nonneg_of_le_pi hL0.le h.L_le_pi]
  have hu' : u < 1 / (6 * (1 + -cos θ)) := by
    have : kL L / (1 + -cos θ) < 1 / 6 / (1 + -cos θ) :=
      div_lt_div_of_pos_right hkL (by linarith)
    rw [div_div] at this; linarith
  obtain ⟨dX, dY₁, dY₂⟩ := deriv_signs h
  refine ⟨⟨mul_pos hs hu0, by nlinarith, hule, hkL6⟩, ⟨hv1, hv53⟩, ⟨h.V_gt, h.V_lt_one⟩,
    dX, dY₁, dY₂, ?_, ?_, ?_⟩
  · have hA : 1 / 2 ≤ phaseA (-cos θ) (sin θ) u := by
      unfold phaseA; have := mul_pos (pow_pos hs 2) hu0; linarith
    have hB : 0 < phaseB (-cos θ) (sin θ) u (Y₁ 0) := by
      unfold phaseB; nlinarith
    obtain ⟨Φ, lam, h1, h2, h3, h4⟩ := phase_exists hA hB hs
    exact ⟨Φ, lam, h1, h2, h3, h4⟩
  · intro Φ₁ l₁ Φ₂ l₂ e₁ e₂
    have hA : 0 < phaseA (-cos θ) (sin θ) u := by
      unfold phaseA; have := mul_pos (pow_pos hs 2) hu0; linarith
    have hB : 0 < phaseB (-cos θ) (sin θ) u (Y₁ 0) := by
      unfold phaseB; nlinarith
    exact phase_unique hA hB hs e₁ e₂
  · intro Φ lam hΦ
    obtain ⟨-, -, hl2, hl11, -, hσ1, hσ2, hσΦ, hΦk, hk4⟩ :=
      phase_bounds hs h.sa ha0 ha1 hL0 hL1 hu0 hu' hv1 hvs hp hΦ
    exact ⟨hl2, hl11, hσ1, hσΦ, hΦk, hk4, half_sub_lt h0 h1 hσ2 hΦ.1⟩

end AngledSofa.Paper.L1612
