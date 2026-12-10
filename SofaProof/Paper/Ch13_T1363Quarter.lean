import SofaProof.Paper.Ch13_T1363Basic

/-!
# Theorem 13.6.3(a): `L < π/4` on `[θ₁, θ₂]`

Theorem 13.6.3(a) states that the length `L = θ − ψ − φ` of the five-phase family satisfies
`L < π/4` on `[θ₁, θ₂]`. In the paper this is "It has L < M < π/4" in the proof of
Theorem 13.6.3 (Section 16.4.3), with `M < π/4` from Section 16.3.2 ("We first show that
0 < M < π/4": at `L = π/4` the half-angle comparison is sharpened to `P(t) > 0` by retaining the
length in the moment bound; then `L + Φ` increases in `L`).

We prove the bound directly at each obtuse-type root (`L_lt_quarter_obtuse`), without the
monotonicity of `L + Φ` in `L`: if `L ≥ π/4`, then `x₀ = θ/2 − L` lies in `[φ, t]`
(`t = (θ − π/2)/2`), and the same two ingredients as in the paper (the Chebyshev comparison
(16.18) and a lower bound `𝗽 ≥ c L³` from the growth of `z` on the uncut arm) give
`P(x₀) > 0`, while the phase-I relations give `P(x₀) ≤ 0`.

Main results: `q4_P_lower` (`s² u ≥ 0.015 L³` on the uncut arm), `L_lt_quarter_obtuse`,
`clause_a_quarter`.
-/

noncomputable section
namespace AngledSofa.Paper.T1363
open Real Set intervalIntegral AngledSofa.ObtuseFive AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments

section Abstract
variable {a s L u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L L u X Y₁ Y₂)
include h

/-- On the uncut arm (`d = L`), `s z = 1 − 𝖺 Y + (X − 1)/2` grows at least linearly:
`s z(x) ≥ 0.18 x` on `[0, L]` (Section 16.3.2: `(e^{-𝗄x} s z)' = e^{-𝗄x} (1 − 𝖺 X)/(2s)` and
`s z(0) = (1 + u)/2 − 𝖺 v > 0`). -/
theorem q4_zeta_lower {x : ℝ} (hx : x ∈ Icc 0 L) :
    0.18 * x ≤ 1 - a * Y₁ x + (X x - 1) / 2 := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have hsl := h.s_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hL0 := h.L_pos
  have hL1 := h.L_le
  have hu0 := h.u_pos
  have hu1 := h.u_lt
  set k := a / s with hk
  set ζ : ℝ → ℝ := fun x => 1 - a * Y₁ x + (X x - 1) / 2 with hζ
  set G : ℝ → ℝ := fun x => exp (-k * x) * ζ x - 0.18 * x with hG
  have hE : ∀ x, HasDerivAt (fun x => exp (-k * x)) (exp (-k * x) * (-k)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-k)).exp
  have hGd : ∀ x, HasDerivAt G (exp (-k * x) * ((1 - a * X x) / (2 * s)) - 0.18) x := by
    intro x
    have hζd : HasDerivAt ζ (-(a * ((a * Y₁ x - (1 + X x) / 2) / s)) + ((1 - a * X x) / s) / 2) x := by
      exact (((h.hY₁ x).const_mul a).const_sub 1).add (((h.hX x).sub_const 1).div_const 2)
    refine (((hE x).mul hζd).sub ((hasDerivAt_id x).const_mul 0.18)).congr_deriv ?_
    simp only [hζ, hk, mul_one]
    field_simp
    ring
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hGd x).continuousAt
  have hmono : MonotoneOn G (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hGc.continuousOn
      (fun t _ => (hGd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hGd t).deriv]
    have ht0 := ht.1.le
    have ht1 := ht.2.le
    have hXt := h.X_le ht0
    -- `𝗄 t ≤ 0.3636`
    have hts : t / s ≤ 0.966 / 0.93 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hsg
    have hkt : k * t ≤ 7 / 20 * (0.966 / 0.93) := by
      have e : k * t = a * (t / s) := by rw [hk]; ring
      rw [e]
      exact mul_le_mul ha1.le hts (by positivity) (by norm_num)
    have hexp : 1 - k * t ≤ exp (-k * t) := by
      have := add_one_le_exp (-k * t); linarith
    have haX : a * X t ≤ 7 / 20 * (1 / 6 + 0.966 / 0.93) := by
      have h1 : a * X t ≤ a * (u + t / s) := mul_le_mul_of_nonneg_left hXt ha0
      have h2 : a * (u + t / s) ≤ 7 / 20 * (1 / 6 + 0.966 / 0.93) :=
        mul_le_mul ha1.le (by linarith) (by positivity) (by norm_num)
      linarith
    have hq : (1 - a * X t) / (2 * s) ≥ (1 - a * X t) / 2 := by
      have hn : 0 ≤ 1 - a * X t := by norm_num at haX ⊢; linarith
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hq0 : 0 ≤ (1 - a * X t) / 2 := by norm_num at haX ⊢; linarith
    have h3 : (1 - k * t) * ((1 - a * X t) / 2) ≤ exp (-k * t) * ((1 - a * X t) / (2 * s)) :=
      mul_le_mul hexp hq hq0 (exp_pos _).le
    norm_num at hkt haX h3 ⊢
    nlinarith
  have hG0 : 0 < G 0 := by
    have hav := h.two_av_lt
    simp only [hG, hζ, mul_zero, exp_zero, one_mul, sub_zero, h.X_zero]
    linarith
  have hGx := hmono ⟨le_rfl, hL0.le⟩ hx hx.1
  have hkx : 0 ≤ k * x := mul_nonneg (div_nonneg ha0 hs.le) hx.1
  have h1 : 0.18 * x ≤ exp (-k * x) * ζ x := by simp only [hG] at hGx; linarith
  have h2 : exp (k * x) * exp (-k * x) = 1 := by rw [← exp_add]; simp
  have h3 : 1 ≤ exp (k * x) := one_le_exp hkx
  have h4 : 0 ≤ 0.18 * x := by have := hx.1; positivity
  have : ζ x = exp (k * x) * (exp (-k * x) * ζ x) := by rw [← mul_assoc, h2, one_mul]
  show 0.18 * x ≤ ζ x
  rw [this]
  nlinarith

/-- **The moment lower bound** on the uncut arm (Section 16.3.2, `𝗽 ≥ (1 − 𝖺u) L k_L/(4s²)` in
weaker numerical form): `s² u = s ∫ K_L z ≥ 0.015 L³`, from `K_L(x) ≥ x(L − x)/L` and
`s z(x) ≥ 0.18 x`. -/
theorem q4_P_lower : 0.015 * L ^ 3 ≤ s ^ 2 * u := by
  have hL0 := h.L_pos
  have hLπ := h.L_le_pi
  have hXc := h.contX
  have hYc := h.contY₁
  have hK := continuous_KL L
  rw [← h.bridge_KL, Zs]
  have e1 : ∫ x in (0 : ℝ)..L, KL L x * (1 - a * pw L Y₁ Y₂ x) =
      ∫ x in (0 : ℝ)..L, KL L x * (1 - a * Y₁ x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hL0.le] at hx
    simp only [MomentSetup.pw_of_le hx.2]
  rw [e1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x => KL L x * (1 - a * Y₁ x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => 1 / 2 * (KL L x * (X x - 1))).intervalIntegrable _ _)]
  have hF : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt (fun x => 0.18 * (x ^ 3 / 3 - x ^ 4 / (4 * L)))
      (x * (L - x) / L * (0.18 * x)) x := by
    intro x _
    have := (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const (4 * L))).const_mul
      (0.18 : ℝ)
    refine this.congr_deriv ?_
    field_simp
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x => x * (L - x) / L * (0.18 * x)).intervalIntegrable _ _)
  have hval : 0.18 * (L ^ 3 / 3 - L ^ 4 / (4 * L)) - 0.18 * ((0 : ℝ) ^ 3 / 3 - 0 ^ 4 / (4 * L)) =
      0.015 * L ^ 3 := by
    field_simp; ring
  rw [hval] at hI
  rw [← hI]
  refine intervalIntegral.integral_mono_on hL0.le
    ((by fun_prop : Continuous fun x => x * (L - x) / L * (0.18 * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x =>
      KL L x * (1 - a * Y₁ x) + 1 / 2 * (KL L x * (X x - 1))).intervalIntegrable _ _)
    fun x hx => ?_
  have h1 := KL_ge hL0 hLπ hx
  have h2 := q4_zeta_lower h hx
  have h3 : 0 ≤ x * (L - x) / L := div_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) hL0.le
  have h4 : 0 ≤ 0.18 * x := by have := hx.1; positivity
  have h5 := mul_le_mul h1 h2 h4 (h3.trans h1)
  have e : KL L x * (1 - a * Y₁ x) + 1 / 2 * (KL L x * (X x - 1)) =
      KL L x * (1 - a * Y₁ x + (X x - 1) / 2) := by ring
  rw [e]
  exact h5

end Abstract
section Root


/-- Trigonometric bounds at the half-angle: from `𝖺 = 2yc < 7/20`, `y = sin t`, `c = cos t`,
`t < π/12`: `y ≤ 0.1781`, `c ≥ 0.983`, `1 − c ≤ y²/1.983`. -/
theorem q4_yc {y c a : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 0.2625) (hc0 : 0 < c) (hpy : y ^ 2 + c ^ 2 = 1)
    (ha : a = 2 * y * c) (ha1 : a < 7 / 20) :
    y ≤ 0.1781 ∧ 0.983 ≤ c ∧ (1 - c) * 1.983 ≤ y ^ 2 := by
  have hc96 : 0.964 ≤ c := by
    by_contra hn; push Not at hn
    nlinarith
  have hy2 : y ≤ 0.1816 := by
    by_contra hn; push Not at hn
    nlinarith
  have hc98 : 0.983 ≤ c := by
    by_contra hn; push Not at hn
    nlinarith
  have hy3 : y ≤ 0.1781 := by
    by_contra hn; push Not at hn
    nlinarith
  refine ⟨hy3, hc98, ?_⟩
  nlinarith

/-- The final numerical inequality of the comparison at `x₀ = θ/2 − L`. -/
theorem q4_numeric {y c P : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 0.1781) (hc0 : 0.983 ≤ c)
    (hcy : (1 - c) * 1.983 ≤ y ^ 2) (hP : 0.007 ≤ P) :
    0 < (c - 1) / 2 + 2 * y ^ 3 + P * c - 5.1 * P * y := by
  have h1 : 0 ≤ (P - 0.007) * (c - 5.1 * y) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 < (c - 1) / 2 + 2 * y ^ 3 + 0.007 * (c - 5.1 * y) := by
    nlinarith [mul_nonneg hy0 (sq_nonneg (y - 0.13)), sq_nonneg (y - 0.13), mul_nonneg hy0 hy0]
  nlinarith


/-- The comparison at `x₀ ∈ [φ, t]` (proof of `L_lt_quarter_obtuse`), in plain variables:
the residual `P(x₀)` of (16.4) is `≤ 0` by the phase-I relations and `> 0` by the moment bounds. -/
theorem q4_core {s a u v lam φ x₀ t P W : ℝ}
    (hs : 0 < s) (ha0 : 0 ≤ a) (hu0 : 0 < u) (hlam : 0 ≤ lam)
    (E1 : 1 / 2 + a + s * (s * u) = s * lam * sin φ + cos φ / 2)
    (E2 : s * (1 + v) - a * (s * u) = s * lam * cos φ - sin φ / 2)
    (hPdef : P = s ^ 2 * u) (hW : W = s * (v - 1)) (hP7 : 0.007 ≤ P) (hWP : W ≤ 5.1 * P)
    (hφ0 : 0 < φ) (hφx : φ ≤ x₀) (hxt : x₀ ≤ t) (ht0 : 0 ≤ t) (ht1 : t < π / 12)
    (hsθ : s = 1 - 2 * sin t ^ 2) (hcθ : a = 2 * sin t * cos t) (ha1 : a < 7 / 20) : False := by
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hP0 : 0 ≤ P := by linarith
  set y := sin t with hy
  set c := cos t with hc
  have hpy : y ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq t
  have hy0 : 0 ≤ y := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hyt : y ≤ t := sin_le ht0
  have hc0 : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 : c ≤ 1 := cos_le_one t
  have hyq : y < 0.2625 := by linarith
  obtain ⟨hy3, hc98, hcy⟩ := q4_yc hy0 hyq hc0 hpy hcθ ha1
  have hx0 : 0 < x₀ := hφ0.trans_le hφx
  set sx := sin x₀ with hsx
  set cx := cos x₀ with hcx
  have hsx0 : 0 ≤ sx := sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith)
  have hsx1 : sx ≤ y := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxt
  have hcx1 : c ≤ cx := cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hxt
  have hcx2 : cx ≤ 1 := cos_le_one _
  -- the residual at `x₀`, two ways
  set R := (1 / 2 + a + s * (s * u)) * cx - (s * (1 + v) - a * (s * u)) * sx - 1 / 2 with hR
  have hR1 : R ≤ 0 := by
    have e1 : sin (φ - x₀) = sin φ * cx - cos φ * sx := by rw [sin_sub]
    have e2 : cos (φ - x₀) = cos φ * cx + sin φ * sx := by rw [cos_sub]
    have hR' : R = s * lam * sin (φ - x₀) - (1 - cos (φ - x₀)) / 2 := by
      rw [hR, E1, E2, e1, e2]; ring
    have h1 : sin (φ - x₀) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have h2 : cos (φ - x₀) ≤ 1 := cos_le_one _
    have h3 : 0 ≤ s * lam := mul_nonneg hs.le hlam
    rw [hR']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3 h1]
  have hR2 : R = (cx - 1) / 2 + (a * cx - 2 * s * sx) - W * sx + (s * u) * (s * cx + a * sx) := by
    rw [hR, hW]; ring
  have hb1 : 2 * y ^ 3 ≤ a * cx - 2 * s * sx := by
    have e : a * c - 2 * s * y = 2 * y ^ 3 := by
      rw [hcθ, hsθ]; linear_combination (2 * y) * hpy
    have := mul_le_mul_of_nonneg_left hcx1 ha0
    have := mul_le_mul_of_nonneg_left hsx1 hs.le
    linarith
  have hb2 : P * c ≤ (s * u) * (s * cx + a * sx) := by
    have hsu : 0 ≤ s * u := mul_nonneg hs.le hu0.le
    have h1 : s * c ≤ s * cx + a * sx := by
      have := mul_le_mul_of_nonneg_left hcx1 hs.le
      linarith [mul_nonneg ha0 hsx0]
    have := mul_le_mul_of_nonneg_left h1 hsu
    have e : P * c = (s * u) * (s * c) := by rw [hPdef]; ring
    rw [e]; exact this
  have hb3 : -(5.1 * P * y) ≤ -(W * sx) := by
    rcases le_or_gt W 0 with hW0 | hW0
    · nlinarith [mul_nonneg hP0 hy0]
    · have h1 : W * sx ≤ W * y := mul_le_mul_of_nonneg_left hsx1 hW0.le
      have h2 : W * y ≤ 5.1 * P * y := mul_le_mul_of_nonneg_right hWP hy0
      linarith
  have key := q4_numeric hy0 hy3 hc98 hcy hP7
  linarith

/-- **`L < π/4` at an obtuse-type root** (Section 16.3.2, "We first show that 0 < M < π/4"
and "It has L < M < π/4" in the proof of Theorem 13.6.3). For `π/2 ≤ θ < θ₂` and a root
`(φ, ψ, λ)` of obtuse type (`θ/2 ≤ ψ`) satisfying the bounds of Lemma 16.1.2, the length
`L = θ − ψ − φ` is `< π/4`.

Proof (a variant of the printed argument, without the monotonicity in `L`): if `L ≥ π/4`, the
point `x₀ = θ/2 − L = ψ + φ − θ/2` lies in `[φ, t]`, `t = (θ − π/2)/2`. The phase-I relations give
`P(x₀) = s λ sin(φ − x₀) − (1 − cos(φ − x₀))/2 ≤ 0` for the residual `P` of (16.4). On the other
hand `P(x₀) ≥ (cos t − 1)/2 + 2 sin³ t + 𝗽 s cos t − s (v − 1) sin t`, the Chebyshev
comparison (16.18) gives `s (v − 1) ≤ (4/L) s 𝗽 ≤ 5.1 s 𝗽`, and the moment lower bound gives
`s 𝗽 ≥ 0.015 L³ ≥ 0.007`; with `sin t ≤ 0.178` (from `𝖺 < 7/20`) this makes `P(x₀) > 0`. -/
theorem L_lt_quarter_obtuse {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hO : ObtuseTypeRoot θ φ ψ lam) (hlam : 0 ≤ lam) : θ - ψ - φ < π / 4 := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ6⟩ := trig_facts hθ
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hpi2 := pi_gt_d2
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hφ0 : 0 < φ := hO.1
  have hψ : θ / 2 ≤ ψ := hO.2.1
  by_contra hL
  push Not at hL
  obtain ⟨S, -⟩ := momentSetup_obtuse hθ hO
  set L := θ - ψ - φ with hLdef
  set u := (fI θ lam φ - tan (θ / 2)) / sin θ with hu
  set v := Y₁a θ φ lam 0 with hv
  have hv' : v = (gI θ lam φ - tan (θ / 2)) / sin θ := Y₁a_zero
  have hτ := tan_half_mul_sin_eq hθ0 hπ
  have E1 := Obtuse.PatternI.phaseA1955 (lam := lam) (φ := φ) hs.ne' hτ
  have E2 := Obtuse.PatternI.phaseB1955 (lam := lam) (φ := φ) hs.ne' hτ
  rw [← hu] at E1 E2
  rw [← hv'] at E2
  -- the moment bounds
  have hP := q4_P_lower S
  have hC := Obtuse.PatternI.MomentSetup1955.cheb1618 S (fun h => absurd h (lt_irrefl _))
  have hL0 := S.L_pos
  have hLπ := S.L_le_pi
  have hk := sixth_sq_le_kL hL0 hLπ
  have hm := third_le_mL hL0 hLπ
  have hu0 := S.u_pos
  set s := sin θ with hsdef
  set a := -cos θ with hadef
  set P := s ^ 2 * u with hPdef
  set W := s * (v - 1) with hW
  have hP0 : 0 ≤ P := by positivity
  have hL3 : 0.4837 ≤ L ^ 3 := by
    have h1 : 0.785 ≤ L := by linarith
    have : (0.785 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    norm_num at this ⊢; linarith
  have hP7 : 0.007 ≤ P := by norm_num at hP hL3 ⊢; nlinarith
  have hWP : W ≤ 5.1 * P := by
    rcases le_or_gt W 0 with hW0 | hW0
    · linarith
    · have h1 : L ^ 2 / 6 * W ≤ kL L * W := mul_le_mul_of_nonneg_right hk hW0.le
      have h2 : (L - mL L) * P ≤ 2 * L / 3 * P := mul_le_mul_of_nonneg_right (by linarith) hP0
      have h3 : L * W ≤ 4 * P := by nlinarith
      have h4 : 0.785 * W ≤ L * W := mul_le_mul_of_nonneg_right (by linarith) hW0.le
      linarith
  -- the half-angle variables
  set t := (θ - π / 2) / 2 with ht
  have hθt : θ = 2 * t + π / 2 := by rw [ht]; ring
  have hsθ : s = 1 - 2 * sin t ^ 2 := by
    rw [hsdef, hθt, sin_add_pi_div_two, cos_two_mul]; have := sin_sq_add_cos_sq t; linarith
  have hcθ : a = 2 * sin t * cos t := by
    rw [hadef, hθt, cos_add_pi_div_two, sin_two_mul]; ring
  have hφx : φ ≤ ψ + φ - θ / 2 := by linarith
  have hxt : ψ + φ - θ / 2 ≤ t := by rw [ht]; linarith
  have ht0 : 0 ≤ t := by rw [ht]; linarith [hθ.1]
  have ht1 : t < π / 12 := by rw [ht]; linarith
  exact q4_core hs ha0 hu0 hlam E1 E2 rfl hW hP7 hWP hφ0 hφx hxt ht0 ht1 hsθ hcθ ha1

/-- **Theorem 13.6.3(a), `L < π/4` on `[θ₁, θ₂]`**: along the family, the length
`L = θ − ψ − φ` satisfies `L < π/4` for `θ₁ ≤ θ ≤ θ₂` (on `[θ₁, θ₂)` the datum is of obtuse type,
`L_lt_quarter_obtuse`; at `θ₂` the regularized endpoint has `L = 0`). -/
theorem clause_a_quarter : ∀ θ ∈ Icc θ₁ θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < π / 4 := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.2 with e | e
  · subst e
    rw [fiveBranch_θ₂]
    simp only [ObtuseMono.endX]
    linarith [pi_pos]
  · have hθ' : θ ∈ Ico (π / 2) θ₂ := ⟨pi_div_two_lt_θ₁.le.trans hθ.1, e⟩
    rw [fiveBranch_of_lt e]
    exact L_lt_quarter_obtuse hθ' (obtuseRoot_of hθ e) (by linarith [(fiveBounds_root hθ').lam_ge])

end Root
end AngledSofa.Paper.T1363
