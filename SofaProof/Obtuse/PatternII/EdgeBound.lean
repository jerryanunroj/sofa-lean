import SofaProof.Obtuse.PatternII.LossRescale

/-!
# The edge estimate `(⋆)` of Lemma 14.2.3

`edgeStar : LossRescale.EdgeStar`: for `π/2 < θ < π`, `2 s (1 + a) ℓ ≥ 1`, with `a = −c` and
`ℓ = s ϱ_A(0)`.

The proof follows Lemmas 14.2.1, 14.2.2 and 14.2.3:

* `wronskian`: `(y² − r²) ∫₀¹ sin(rt) sin(yt) dt = r cos r sin y − y sin r cos y` (proof of
  Lemma 14.2.2);
* `integral_sin_sq_le`: `∫₀¹ sin²(yt) dt ≤ sin² y/(2 + cos y)` for `0 < y ≤ π/2` ((14.x) of
  Lemma 14.2.1, through `y (1 + 2 cos y) ≤ sin y (2 + cos y)`);
* with `r = γ`, `y = X` and `cos X ≥ a/2` this gives `D = 2a − σ̂ cot X ≤ 3a²γ/(s(4 + a))`
  ((14.x) of Lemma 14.2.2), then `(1 + a) γ ≤ 2s` gives `D ≤ a(1 + 2a)/(3 + 2a)`, that is
  `σ̂ cos X (3 + 2a) ≥ a (5 + 2a) sin X` (`sigmaHat_cot_X_ge`);
* `2 s² (1 + a) ϱ_A(0) − 1` is a positive multiple of `(3 + 2a) σ̂ cos X − a(5 + 2a) sin X`.

In the paper the mixed integral is bounded by `∫ f_X²` (monotonicity of normalized sines); here we
use `2 f_γ f_X ≤ f_γ² + f_X²` and the bound of Lemma 14.2.1 for both squares, which gives the same
constant `2/(4 + a)`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set MeasureTheory

namespace LossRescale

/-- The Wronskian identity of the proof of Lemma 14.2.2. -/
theorem wronskian (r y : ℝ) :
    (y ^ 2 - r ^ 2) * ∫ t in (0 : ℝ)..1, sin (r * t) * sin (y * t) =
      r * cos r * sin y - y * sin r * cos y := by
  rw [← intervalIntegral.integral_const_mul]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => r * cos (r * t) * sin (y * t) - y * sin (r * t) * cos (y * t))
      ((y ^ 2 - r ^ 2) * (sin (r * t) * sin (y * t))) t := by
    intro t _
    have hr : HasDerivAt (fun t => r * t) r t := by simpa using (hasDerivAt_id t).const_mul r
    have hy : HasDerivAt (fun t => y * t) y t := by simpa using (hasDerivAt_id t).const_mul y
    have := (((hr.cos.const_mul r).mul hy.sin).sub ((hr.sin.const_mul y).mul hy.cos))
    refine this.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- `∫₀¹ sin²(yt) dt = (y − sin y cos y)/(2y)`. -/
theorem integral_sin_sq {y : ℝ} (hy : y ≠ 0) :
    ∫ t in (0 : ℝ)..1, sin (y * t) ^ 2 = (y - sin y * cos y) / (2 * y) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t / 2 - sin (2 * y * t) / (4 * y))
      (sin (y * t) ^ 2) t := by
    intro t _
    have h2 : HasDerivAt (fun t => 2 * y * t) (2 * y) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * y)
    have := ((hasDerivAt_id t).div_const 2).sub (h2.sin.div_const (4 * y))
    refine this.congr_deriv ?_
    have e : cos (2 * y * t) = 1 - 2 * sin (y * t) ^ 2 := by
      rw [show 2 * y * t = 2 * (y * t) by ring, cos_two_mul, cos_sq']; ring
    rw [e]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  have e : sin (2 * y * 1) = 2 * sin y * cos y := by rw [mul_one, sin_two_mul]
  simp only [mul_zero, sin_zero, zero_div, sub_zero, e]
  field_simp
  ring

/-- `y (1 + 2 cos y) ≤ sin y (2 + cos y)` on `[0, π]`: the difference vanishes at `0` and has
derivative `2 sin y (y − sin y) ≥ 0`. -/
theorem mul_one_add_two_cos_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π) :
    y * (1 + 2 * cos y) ≤ sin y * (2 + cos y) := by
  set g : ℝ → ℝ := fun y => sin y * (2 + cos y) - y * (1 + 2 * cos y) with hg
  have hd : ∀ x, HasDerivAt g (2 * sin x * (x - sin x)) x := by
    intro x
    have := ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).const_add 2)).sub
      ((hasDerivAt_id x).mul (((hasDerivAt_cos x).const_mul 2).const_add 1))
    refine this.congr_deriv ?_
    simp only [id]
    nlinarith [sin_sq_add_cos_sq x]
  have hmono : MonotoneOn g (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
    have := sin_le hx.1.le
    nlinarith
  have := hmono ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp only [hg, sin_zero, zero_mul, cos_zero, sub_zero] at this
  linarith

/-- **Lemma 14.2.1**, (14.x): `∫₀¹ sin²(yt) dt ≤ sin² y/(2 + cos y)` for `0 < y ≤ π/2`. -/
theorem integral_sin_sq_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) :
    ∫ t in (0 : ℝ)..1, sin (y * t) ^ 2 ≤ sin y ^ 2 / (2 + cos y) := by
  rw [integral_sin_sq h0.ne']
  have hc : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have key := mul_one_add_two_cos_le h0.le (by linarith [pi_pos])
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key hc
  nlinarith [sin_sq_add_cos_sq y]

/-- The mixed integral: `2 ∫₀¹ sin(rt) sin(yt) ≤ sin r sin y (1/(2 + cos r) + 1/(2 + cos y))`
for `0 < r, y ≤ π/2`, from `2 sin r sin y uv ≤ sin² y u² + sin² r v²`. -/
theorem integral_mixed_le {r y : ℝ} (hr0 : 0 < r) (hr1 : r ≤ π / 2) (hy0 : 0 < y)
    (hy1 : y ≤ π / 2) :
    2 * ∫ t in (0 : ℝ)..1, sin (r * t) * sin (y * t) ≤
      sin r * sin y * (1 / (2 + cos r) + 1 / (2 + cos y)) := by
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr0 (by linarith [pi_pos])
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hpt : ∀ t, 2 * (sin (r * t) * sin (y * t)) ≤
      sin y / sin r * sin (r * t) ^ 2 + sin r / sin y * sin (y * t) ^ 2 := by
    intro t
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ hsr.ne' hsy.ne', le_div_iff₀
      (by positivity)]
    nlinarith [sq_nonneg (sin y * sin (r * t) - sin r * sin (y * t))]
  have hm : ∫ t in (0 : ℝ)..1, 2 * (sin (r * t) * sin (y * t)) ≤
      ∫ t in (0 : ℝ)..1, (sin y / sin r * sin (r * t) ^ 2 + sin r / sin y * sin (y * t) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (by
      apply Continuous.intervalIntegrable; fun_prop) (by
      apply Continuous.intervalIntegrable; fun_prop) fun t _ => hpt t
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by
      apply Continuous.intervalIntegrable; fun_prop) (by
      apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm
  have k1 := integral_sin_sq_le hr0 hr1
  have k2 := integral_sin_sq_le hy0 hy1
  have k1' := mul_le_mul_of_nonneg_left k1 (div_pos hsy hsr).le
  have k2' := mul_le_mul_of_nonneg_left k2 (div_pos hsr hsy).le
  have e1 : sin y / sin r * (sin r ^ 2 / (2 + cos r)) = sin r * sin y * (1 / (2 + cos r)) := by
    field_simp
  have e2 : sin r / sin y * (sin y ^ 2 / (2 + cos y)) = sin r * sin y * (1 / (2 + cos y)) := by
    field_simp
  linarith

/-- The algebraic core of Lemma 14.2.2, over plain real variables: from the Wronskian identity
`hW`, the mixed-integral bound `hM`, `cos X ≥ a/2` and `(1 + a) γ ≤ 2 s`, deduce
`σ̂ cos X (3 + 2a) ≥ a (5 + 2a) sin X`. -/
theorem lem1422_core {a s γ σ X sX cX I : ℝ} (hs0 : 0 < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hγ0 : 0 < γ) (hσ0 : 0 < σ) (hσ2 : σ ^ 2 = 4 - a ^ 2) (hs2 : s ^ 2 = 1 - a ^ 2)
    (hXdef : X * (2 * s) = γ * σ) (hsX : 0 < sX) (hcXa : a / 2 ≤ cX)
    (hW : (X ^ 2 - γ ^ 2) * I = γ * a * sX - X * s * cX)
    (hM : 2 * I ≤ s * sX * (1 / (2 + a) + 1 / (2 + cX)))
    (hP : (1 + a) * γ ≤ 2 * s) :
    a * (5 + 2 * a) * sX ≤ (3 + 2 * a) * (σ * cX) := by
  have hσs : 2 * s ≤ σ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hσ0.le (two_ne_zero)]
    nlinarith [sq_nonneg a]
  have hXγ : γ ≤ X := by
    have : γ * (2 * s) ≤ X * (2 * s) := by
      rw [hXdef]; exact mul_le_mul_of_nonneg_left hσs hγ0.le
    exact le_of_mul_le_mul_right this (by positivity)
  have hb1 : 1 / (2 + a) ≤ 2 / (4 + a) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hb2 : 1 / (2 + cX) ≤ 2 / (4 + a) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hM' : I ≤ s * sX * (2 / (4 + a)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (mul_pos hs0 hsX).le
    linarith
  have hXγ2 : 0 ≤ X ^ 2 - γ ^ 2 := by
    have := pow_le_pow_left₀ hγ0.le hXγ 2
    linarith
  have hWle : γ * a * sX - X * s * cX ≤ (X ^ 2 - γ ^ 2) * (s * sX * (2 / (4 + a))) := by
    rw [← hW]; exact mul_le_mul_of_nonneg_left hM' hXγ2
  -- `4 s² (X² − γ²) = 3 a² γ²` and `X s = γ σ / 2`
  have hX2 : (X ^ 2 - γ ^ 2) * (4 * s ^ 2) = γ ^ 2 * (3 * a ^ 2) := by
    have : (X * (2 * s)) ^ 2 = (γ * σ) ^ 2 := by rw [hXdef]
    linear_combination this + γ ^ 2 * hσ2 - 4 * γ ^ 2 * hs2
  have hXs : X * s = γ * σ / 2 := by linarith
  -- multiply `hWle` by `4 s² (4 + a) > 0`
  have h4a : 0 < 4 + a := by linarith
  have hWle2 : (γ * a * sX - γ * σ / 2 * cX) * (4 * s ^ 2 * (4 + a)) ≤
      γ ^ 2 * (3 * a ^ 2) * (s * sX * 2) := by
    have e : (X ^ 2 - γ ^ 2) * (s * sX * (2 / (4 + a))) * (4 * s ^ 2 * (4 + a)) =
        (X ^ 2 - γ ^ 2) * (4 * s ^ 2) * (s * sX * 2) := by
      field_simp
    rw [← hXs]
    have := mul_le_mul_of_nonneg_right hWle (by positivity : (0 : ℝ) ≤ 4 * s ^ 2 * (4 + a))
    rw [e, hX2] at this
    exact this
  -- divide by `2 γ s`: `(2a sX − σ cX) s (4 + a) ≤ 3 a² γ sX`
  have hD : (2 * a * sX - σ * cX) * (s * (4 + a)) ≤ 3 * a ^ 2 * γ * sX := by
    have : γ * (2 * s) * ((2 * a * sX - σ * cX) * (s * (4 + a))) ≤
        γ * (2 * s) * (3 * a ^ 2 * γ * sX) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- `(1 + a) γ ≤ 2 s` gives `(2a sX − σ cX)(1 + a)(4 + a) ≤ 6 a² sX`
  have hD2 : (2 * a * sX - σ * cX) * ((1 + a) * (4 + a)) ≤ 6 * a ^ 2 * sX := by
    have k := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 3 * a ^ 2 * sX)
    have k2 := mul_le_mul_of_nonneg_right hD (by linarith : (0 : ℝ) ≤ 1 + a)
    have : s * ((2 * a * sX - σ * cX) * ((1 + a) * (4 + a))) ≤ s * (6 * a ^ 2 * sX) := by
      linarith
    exact le_of_mul_le_mul_left this hs0
  -- `6 a²/((1 + a)(4 + a)) ≤ a(1 + 2a)/(3 + 2a)`
  have hpoly : 0 ≤ (1 - a) * (4 - a - 2 * a ^ 2) := mul_nonneg (by linarith) (by nlinarith)
  have hD3 : (1 + a) * (4 + a) * ((2 * a * sX - σ * cX) * (3 + 2 * a)) ≤
      (1 + a) * (4 + a) * (a * (1 + 2 * a) * sX) := by
    have := mul_nonneg (mul_nonneg ha0.le hsX.le) hpoly
    have k := mul_le_mul_of_nonneg_right hD2 (by linarith : (0 : ℝ) ≤ 3 + 2 * a)
    linarith
  have hfin : (2 * a * sX - σ * cX) * (3 + 2 * a) ≤ a * (1 + 2 * a) * sX :=
    le_of_mul_le_mul_left hD3 (by positivity)
  linarith

section Angle

variable {θ : ℝ} (h : Teardrop.Angle θ) (hθ : π / 2 < θ)
include h hθ

/-- **Lemma 14.2.2** in the form `D = 2a − σ̂ cot X ≤ a(1 + 2a)/(3 + 2a)`:
`σ̂ cos X (3 + 2a) ≥ a (5 + 2a) sin X`, `a = −c`. -/
theorem sigmaHat_cot_X_ge :
    -cos θ * (5 + 2 * -cos θ) * sin (Teardrop.X θ) ≤
      (3 + 2 * -cos θ) * (Teardrop.sigmaHat θ * cos (Teardrop.X θ)) := by
  have hs0 : 0 < sin θ := h.sin_pos
  have hc := SupportII.cos_neg' hθ h.lt
  have hc1 := h.neg_one_lt_cos
  have hγ0 : 0 < π - θ := h.gamma_pos
  have hγ1 : π - θ ≤ π / 2 := h.gamma_le
  have hX0 : 0 < Teardrop.X θ := h.X_pos
  have hX1 : Teardrop.X θ ≤ π / 2 := h.X_le_pi_div_two
  have hXdef : Teardrop.X θ * (2 * sin θ) = (π - θ) * Teardrop.sigmaHat θ := by
    unfold Teardrop.X; field_simp
  have hcXa : -cos θ / 2 ≤ cos (Teardrop.X θ) := by
    have hα := h.α_le
    have : cos (Teardrop.Angle.α θ) ≤ cos (Teardrop.X θ) :=
      cos_le_cos_of_nonneg_of_le_pi hX0.le (by linarith [pi_pos]) h.X_le_α
    rwa [h.cos_α] at this
  have hW := wronskian (π - θ) (Teardrop.X θ)
  have hM := integral_mixed_le hγ0 hγ1 hX0 hX1
  rw [h.sin_gamma, h.cos_gamma] at hM hW
  have hP : (1 + -cos θ) * (π - θ) ≤ 2 * sin θ := by
    have k := mul_cos_le_sin (x := (π - θ) / 2) (by linarith) (by linarith [pi_pos])
    have e1 : 1 + -cos θ = 2 * cos ((π - θ) / 2) ^ 2 := by
      rw [← h.cos_gamma, show π - θ = 2 * ((π - θ) / 2) by ring, cos_two_mul]; ring_nf
    have e2 : sin θ = 2 * sin ((π - θ) / 2) * cos ((π - θ) / 2) := by
      rw [← h.sin_gamma, show π - θ = 2 * ((π - θ) / 2) by ring, sin_two_mul]; ring_nf
    have hc2 : 0 ≤ cos ((π - θ) / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left k hc2]
  exact lem1422_core hs0 (by linarith) (by linarith) hγ0 h.sigmaHat_pos
    (by rw [h.sigmaHat_sq]; ring) (by nlinarith [sin_sq_add_cos_sq θ]) hXdef h.sin_X_pos hcXa
    hW (by linarith) hP

/-- **Lemma 14.2.3**, `(⋆)`: `2 s² (1 + a) ϱ_A(0) ≥ 1`. -/
theorem edge_star : 1 ≤ 2 * sin θ * (1 - cos θ) * (sin θ * Teardrop.ρA θ 0) := by
  have key := sigmaHat_cot_X_ge h hθ
  rw [h.ρA_zero_eq, Teardrop.m]
  have hs := h.sin_pos
  have hσ := h.sigmaHat_pos
  have hχ := Teardrop.sigmaHat_mul_χ θ
  have hΦ := h.Φ_pos
  have h2 := Teardrop.two_add_cos_pos θ
  have hc := SupportII.cos_neg' hθ h.lt
  have hc1 := h.neg_one_lt_cos
  have hsX := h.sin_X_pos
  have hs2 : sin θ ^ 2 = 1 - cos θ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  -- `2 s² (1 + a) ϱ_A(0) − 1 = a (2 − a) [(3 + 2a) σ̂ cos X − a(5 + 2a) sin X] / (σ̂ (2 − a) Φ₊)`
  have e : 2 * sin θ * (1 - cos θ) * (sin θ * (1 / (2 + cos θ) +
      -3 * cos θ / (2 * (2 + cos θ) * sin θ ^ 2 * (cos (Teardrop.X θ) +
        Teardrop.χ θ * sin (Teardrop.X θ))) * (cos (Teardrop.X θ) -
          Teardrop.χ θ * sin (Teardrop.X θ)))) - 1 =
      -cos θ * ((3 + 2 * -cos θ) * (Teardrop.sigmaHat θ * cos (Teardrop.X θ)) -
        -cos θ * (5 + 2 * -cos θ) * sin (Teardrop.X θ)) /
      (Teardrop.sigmaHat θ * (cos (Teardrop.X θ) + Teardrop.χ θ * sin (Teardrop.X θ))) := by
    have hχ' : Teardrop.χ θ = (2 + cos θ) / Teardrop.sigmaHat θ := by
      rw [← hχ]; field_simp
    rw [hχ']
    have hcX := h.cos_X_nonneg
    have hne : cos θ * sin (Teardrop.X θ) + cos (Teardrop.X θ) * Teardrop.sigmaHat θ +
        sin (Teardrop.X θ) * 2 ≠ 0 := by
      have : 0 < cos (Teardrop.X θ) * Teardrop.sigmaHat θ +
          (2 + cos θ) * sin (Teardrop.X θ) := by positivity
      intro e; apply this.ne'; linarith
    have hne2 : cos (Teardrop.X θ) + (2 + cos θ) / Teardrop.sigmaHat θ * sin (Teardrop.X θ) ≠ 0 := by
      have : 0 < cos (Teardrop.X θ) + (2 + cos θ) / Teardrop.sigmaHat θ * sin (Teardrop.X θ) := by
        positivity
      exact this.ne'
    field_simp
    rw [hs2]
    ring
  have : 0 ≤ -cos θ * ((3 + 2 * -cos θ) * (Teardrop.sigmaHat θ * cos (Teardrop.X θ)) -
        -cos θ * (5 + 2 * -cos θ) * sin (Teardrop.X θ)) /
      (Teardrop.sigmaHat θ * (cos (Teardrop.X θ) + Teardrop.χ θ * sin (Teardrop.X θ))) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

end Angle

/-- **Lemma 14.2.3**, the edge estimate `(⋆)`. -/
theorem edgeStar : EdgeStar := fun _ h0 h1 => edge_star (FullTurn.angle h0 h1) h0

end LossRescale

end AngledSofa.Obtuse
