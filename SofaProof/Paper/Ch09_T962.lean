import SofaProof.Acute.Conc96Squares
import SofaProof.Acute.Functional

/-!
# Theorem 9.6.2 (Sum of squares), general `χ` and every split `m`

For `0 < φ < χ < θ < π`, consider the quadratic expression of Proposition 9.6.1 on Lipschitz
support data `(a, b, p, r)` with the end conditions (9.3) (`thm962Q`). Let `x_λ` interpolate
linearly between two sets of data, and let `x, y, ϖ, ϱ` be the differences, so that (9.3) gives
`x(θ) = y(0) = 0`, `ϖ(φ) = −x(φ)`, `ϖ(θ) = 0`, `ϱ(χ) = −y(χ)`, `ϱ(0) = 0`. Put
`ξ = (y − c x)/s − x'`, `η = y' + (x − c y)/s`, `w₂ = (x sin t + y sin(θ − t))/s`.
**Theorem 9.6.2** says that for every `m ∈ [φ, χ]`,
`−d²/dλ² Q_θ(x_λ) = ∫_φ^m ξ² + ∫_m^χ η² + Σ_m`, where
`Σ_m = ∫_{[0,φ] ∪ [m,θ]} (x' + x cot(θ − t))² + ∫_φ^θ (ϖ' + ϖ cot(θ − t))²
      + ∫_{[0,m] ∪ [χ,θ]} (y' − y cot t)² + ∫_0^χ (ϱ' − ϱ cot t)² + s w₂(m)²/(sin m sin(θ − m))`.

* `thm962_second_variation`: along `x_λ`, the expression of Proposition 9.6.1 is
  `Q(x_0) + B λ − ½ N λ²`, where `N = thm962NQ` is the expression displayed in the proof of
  Theorem 9.6.2. Hence `−d²/dλ² Q_θ(x_λ) = N` (`thm962_deriv2`).
* `thm962`: `N = ∫_φ^m ξ² + ∫_m^χ η² + Σ_m` for every `m ∈ [φ, χ]`, with all squares
  integrable.
* `thm962_data`: the statement as printed, for two sets of data with the end conditions (9.3).

Here `Sq.gR θ t = cot(θ − t)` and `Sq.gL 0 t = cot t` (in the form `cos(t − 0)/sin(t − 0)`), and
`Sq.W θ x y = w × w'`. Lipschitz functions are taken on all of `ℝ`. Only their values on
`[0, θ]` enter, so this loses no generality.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set MeasureTheory Filter Topology
open scoped Interval
open AngledSofa.Acute.Conc96.Sq

variable {θ φ χ : ℝ}

/-! ## Two more one-dimensional identities -/

/-- **(8.7) in the `α` frame**, integrated: with `ξ = (y − c x)/s − x'`, `z_α = (y − c x)/s`,
`∫ (x'² − x² + w × w') = ∫ ξ² + [x z_α]`. -/
theorem thm962_core_alpha (hs : sin θ ≠ 0) {x y : ℝ → ℝ} {Lx Ly : NNReal}
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) {a b : ℝ} :
    IntervalIntegrable (fun t => ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) volume a b ∧
    ∫ t in a..b, (deriv x t ^ 2 - x t ^ 2 + W θ x y t) =
      (∫ t in a..b, ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) +
        (x b * ((y b - cos θ * x b) / sin θ) - x a * ((y a - cos θ * x a) / sin θ)) := by
  have hxac := ac_of_lipschitz hx a b
  have hyac := ac_of_lipschitz hy a b
  have hzac : AbsolutelyContinuousOnInterval
      (fun t => (sin θ)⁻¹ * (y t - cos θ * x t)) a b :=
    (hyac.fun_sub (hxac.const_mul (cos θ))).const_mul (sin θ)⁻¹
  have hPac := hxac.fun_mul hzac
  have hFTC := hPac.integral_deriv_eq_sub
  have iP := hPac.intervalIntegrable_deriv
  have iE := intervalIntegrable_E hx a b
  have iW := intervalIntegrable_W (θ := θ) hx hy a b
  have hae : ∀ᵐ t, t ∈ Ι a b → ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2 =
      (deriv x t ^ 2 - x t ^ 2 + W θ x y t) -
        deriv (fun i => x i * ((sin θ)⁻¹ * (y i - cos θ * x i))) t := by
    filter_upwards [hx.ae_differentiableAt, hy.ae_differentiableAt] with t hdx hdy _
    have hd : HasDerivAt (fun i => x i * ((sin θ)⁻¹ * (y i - cos θ * x i)))
        (deriv x t * ((sin θ)⁻¹ * (y t - cos θ * x t)) +
          x t * ((sin θ)⁻¹ * (deriv y t - cos θ * deriv x t))) t :=
      hdx.hasDerivAt.mul ((hdy.hasDerivAt.sub (hdx.hasDerivAt.const_mul (cos θ))).const_mul
        (sin θ)⁻¹)
    rw [hd.deriv, W]
    field_simp
    linear_combination (x t ^ 2) * sin_sq_add_cos_sq θ
  have iS : IntervalIntegrable (fun t => ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2)
      volume a b :=
    ((iE.add iW).sub iP).congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae] with t ht h
      exact (h ht).symm)
  refine ⟨iS, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub (iE.add iW) iP, hFTC]
  field_simp
  ring

/-- **(8.8)** with `D = sin(c − t)` up to its zero `t = c`, where `p(c) = 0`, on an interval of
length `< π`. -/
theorem thm962_singR {p : ℝ → ℝ} {L : NNReal} (hp : LipschitzWith L p) {a c : ℝ} (hac : a < c)
    (hca : c - a < π) (hpc : p c = 0) :
    IntervalIntegrable (fun t => (deriv p t + p t * gR c t) ^ 2) volume a c ∧
    ∫ t in a..c, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in a..c, (deriv p t + p t * gR c t) ^ 2) + gR c a * p a ^ 2 := by
  rcases le_or_gt (c - a) (π / 2) with h | h
  · exact integral_E_singR hp hac h hpc
  · set b := c - π / 2
    have hab : a < b := by simp only [b]; linarith
    have hbc : b < c := by simp only [b]; linarith [pi_pos]
    obtain ⟨i1, e1⟩ := integral_E_regR hp hab.le hbc hca
    obtain ⟨i2, e2⟩ := integral_E_singR hp hbc (by simp only [b]; linarith) hpc
    have iE := intervalIntegrable_E hp
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (iE a b) (iE b c), e1, e2,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    ring

/-- **(8.8)** with `D = sin(t − c)` from its zero `t = c`, where `p(c) = 0`, on an interval of
length `< π`. -/
theorem thm962_singL {p : ℝ → ℝ} {L : NNReal} (hp : LipschitzWith L p) {b c : ℝ} (hcb : c < b)
    (hbc : b - c < π) (hpc : p c = 0) :
    IntervalIntegrable (fun t => (deriv p t - p t * gL c t) ^ 2) volume c b ∧
    ∫ t in c..b, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in c..b, (deriv p t - p t * gL c t) ^ 2) + gL c b * p b ^ 2 := by
  rcases le_or_gt (b - c) (π / 2) with h | h
  · exact integral_E_singL hp hcb h hpc
  · set d := c + π / 2
    have hcd : c < d := by simp only [d]; linarith [pi_pos]
    have hdb : d < b := by simp only [d]; linarith
    obtain ⟨i1, e1⟩ := integral_E_singL hp hcd (by simp only [d]; linarith) hpc
    obtain ⟨i2, e2⟩ := integral_E_regL hp hdb.le hcd hbc
    have iE := intervalIntegrable_E hp
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (iE c d) (iE d b), e1, e2,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    ring

/-! ## The negative second variation and the squares -/

/-- The negative second variation in the proof of Theorem 9.6.2, with `E(p) = p'² − p²`,
`k = cot θ`, `z_α = (y − c x)/s`, `z_β = (c y − x)/s`:
`∫₀^θ (E(x) + E(y)) − k (x(0)² + y(θ)²) + ∫_φ^θ E(ϖ) + ∫₀^χ E(ϱ) + ∫_φ^χ w × w'
  + (x z_α)(φ) − (y z_β)(χ)`. -/
def thm962NQ (θ φ χ : ℝ) (x y ϖ ϱ : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..θ, (deriv x t ^ 2 - x t ^ 2)) + (∫ t in (0:ℝ)..θ, (deriv y t ^ 2 - y t ^ 2)) -
    cos θ / sin θ * (x 0 ^ 2 + y θ ^ 2) + (∫ t in φ..θ, (deriv ϖ t ^ 2 - ϖ t ^ 2)) +
    (∫ t in (0:ℝ)..χ, (deriv ϱ t ^ 2 - ϱ t ^ 2)) + (∫ t in φ..χ, W θ x y t) +
    x φ * ((y φ - cos θ * x φ) / sin θ) - y χ * ((cos θ * y χ - x χ) / sin θ)

/-- `Σ_m` of (9.4). -/
def thm962Sigma (θ φ χ m : ℝ) (x y ϖ ϱ : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..φ, (deriv x t + x t * gR θ t) ^ 2) +
    (∫ t in m..θ, (deriv x t + x t * gR θ t) ^ 2) +
    (∫ t in φ..θ, (deriv ϖ t + ϖ t * gR θ t) ^ 2) +
    (∫ t in (0:ℝ)..m, (deriv y t - y t * gL 0 t) ^ 2) +
    (∫ t in χ..θ, (deriv y t - y t * gL 0 t) ^ 2) +
    (∫ t in (0:ℝ)..χ, (deriv ϱ t - ϱ t * gL 0 t) ^ 2) +
    sin θ * ((x m * sin m + y m * sin (θ - m)) / sin θ) ^ 2 / (sin m * sin (θ - m))

variable {Lx Ly Lp Lr : NNReal}

/-- **Theorem 9.6.2 (Sum of squares)**, for `0 < φ < χ < θ < π` and every split `m ∈ [φ, χ]`:
for Lipschitz differences `x, y, ϖ, ϱ` with the end conditions (9.3),
`N = ∫_φ^m ξ² + ∫_m^χ η² + Σ_m`, where `N = −d²/dλ² Q_θ(x_λ)` (`thm962_deriv2`). All the
squares are integrable. -/
theorem thm962 (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π) {x y ϖ ϱ : ℝ → ℝ}
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ χ = -y χ) {m : ℝ} (hm : m ∈ Icc φ χ) :
    IntervalIntegrable (fun t => ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) volume φ m ∧
    IntervalIntegrable (fun t => (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) volume m χ ∧
    IntervalIntegrable (fun t => (deriv x t + x t * gR θ t) ^ 2) volume 0 φ ∧
    IntervalIntegrable (fun t => (deriv x t + x t * gR θ t) ^ 2) volume m θ ∧
    IntervalIntegrable (fun t => (deriv ϖ t + ϖ t * gR θ t) ^ 2) volume φ θ ∧
    IntervalIntegrable (fun t => (deriv y t - y t * gL 0 t) ^ 2) volume 0 m ∧
    IntervalIntegrable (fun t => (deriv y t - y t * gL 0 t) ^ 2) volume χ θ ∧
    IntervalIntegrable (fun t => (deriv ϱ t - ϱ t * gL 0 t) ^ 2) volume 0 χ ∧
    thm962NQ θ φ χ x y ϖ ϱ =
      (∫ t in φ..m, ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) +
        (∫ t in m..χ, (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) +
        thm962Sigma θ φ χ m x y ϖ ϱ := by
  have hpi := pi_pos
  have hθ0 : 0 < θ := by linarith
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθ).ne'
  have hm0 : 0 < m := by linarith [hm.1]
  have hmθ : m < θ := by linarith [hm.2]
  have hsm : sin m ≠ 0 := (sin_pos_of_pos_of_lt_pi hm0 (by linarith)).ne'
  have hsθm : sin (θ - m) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  -- the pieces
  obtain ⟨ix1, ex1⟩ := integral_E_regR hx (a := 0) (b := φ) (c := θ) hφ0.le (by linarith)
    (by linarith)
  obtain ⟨ix2, ex2⟩ := thm962_core_alpha hs hx hy (a := φ) (b := m)
  obtain ⟨ix3, ex3⟩ := thm962_singR hx hmθ (by linarith) hxθ
  obtain ⟨iy1, ey1⟩ := thm962_singL hy hm0 (by linarith) hy0
  obtain ⟨iy2, ey2⟩ := integral_core_eq hs hx hy (a := m) (b := χ)
  obtain ⟨iy3, ey3⟩ := integral_E_regL hy (a := χ) (b := θ) (c := 0) hχθ.le (by linarith)
    (by linarith)
  obtain ⟨ip, ep⟩ := thm962_singR hp (a := φ) (c := θ) (by linarith) (by linarith) hpθ
  obtain ⟨ir, er⟩ := thm962_singL hr (c := 0) (b := χ) (by linarith) (by linarith) hr0
  refine ⟨ix2, iy2, ix1, ix3, ip, iy1, iy3, ir, ?_⟩
  have iEx := intervalIntegrable_E hx
  have iEy := intervalIntegrable_E hy
  have iW := intervalIntegrable_W (θ := θ) hx hy
  have sx : ∫ t in (0:ℝ)..θ, (deriv x t ^ 2 - x t ^ 2) =
      (∫ t in (0:ℝ)..φ, (deriv x t ^ 2 - x t ^ 2)) +
        (∫ t in φ..m, (deriv x t ^ 2 - x t ^ 2)) + ∫ t in m..θ, (deriv x t ^ 2 - x t ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iEx 0 φ) (iEx φ m),
      intervalIntegral.integral_add_adjacent_intervals (iEx 0 m) (iEx m θ)]
  have sy : ∫ t in (0:ℝ)..θ, (deriv y t ^ 2 - y t ^ 2) =
      (∫ t in (0:ℝ)..m, (deriv y t ^ 2 - y t ^ 2)) +
        (∫ t in m..χ, (deriv y t ^ 2 - y t ^ 2)) + ∫ t in χ..θ, (deriv y t ^ 2 - y t ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iEy 0 m) (iEy m χ),
      intervalIntegral.integral_add_adjacent_intervals (iEy 0 χ) (iEy χ θ)]
  have sW : ∫ t in φ..χ, W θ x y t = (∫ t in φ..m, W θ x y t) + ∫ t in m..χ, W θ x y t :=
    (intervalIntegral.integral_add_adjacent_intervals (iW φ m) (iW m χ)).symm
  have cx : ∫ t in φ..m, (deriv x t ^ 2 - x t ^ 2 + W θ x y t) =
      (∫ t in φ..m, (deriv x t ^ 2 - x t ^ 2)) + ∫ t in φ..m, W θ x y t :=
    intervalIntegral.integral_add (iEx φ m) (iW φ m)
  have cy : ∫ t in m..χ, (deriv y t ^ 2 - y t ^ 2 + W θ x y t) =
      (∫ t in m..χ, (deriv y t ^ 2 - y t ^ 2)) + ∫ t in m..χ, W θ x y t :=
    intervalIntegral.integral_add (iEy m χ) (iW m χ)
  have g1 : gR θ 0 = cos θ / sin θ := by simp [gR]
  have g2 : gL 0 θ = cos θ / sin θ := by simp [gL]
  -- the height term
  have hh := sosHeight_mul θ m x y hs hsm hsθm
  have hH : sin θ * ((x m * sin m + y m * sin (θ - m)) / sin θ) ^ 2 / (sin m * sin (θ - m)) =
      sosHeight θ m x y := by
    have hne : sin m * sin (θ - m) * sin θ ≠ 0 := mul_ne_zero (mul_ne_zero hsm hsθm) hs
    rw [(eq_div_iff hne).2 hh]
    field_simp
  unfold thm962NQ thm962Sigma
  rw [hH, sx, sy, sW]
  unfold sosHeight
  rw [g1] at ex1
  rw [g2] at ey3
  rw [hpφ, neg_sq] at ep
  rw [hrχ, neg_sq] at er
  rw [cx] at ex2
  rw [cy] at ey2
  linarith

/-! ## The second variation of the expression of Proposition 9.6.1 -/

/-- `κ_β = (c (b − 1) − (a − 1))/s`. -/
def thm962kapB (θ a b : ℝ) : ℝ := (cos θ * (b - 1) - (a - 1)) / sin θ

/-- **The expression of Proposition 9.6.1** in support data `(a, b, p, r)`:
`½ ∫₀^θ (a² − a'² + b² − b'²) + (k/2)(a(0)² + b(θ)²) − ½ ∫_φ^χ q × q'
 + ½ (1 − a(φ)) κ_α(φ) − ½ ∫_φ^θ (p'² − p²) − ½ (1 − b(χ)) κ_β(χ) − ½ ∫₀^χ (r'² − r²)`,
with `q × q' = Fn.crossX`. -/
def thm962Q (θ φ χ : ℝ) (a b p r : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0:ℝ)..θ, (a t ^ 2 - deriv a t ^ 2 + b t ^ 2 - deriv b t ^ 2)) +
    cos θ / sin θ / 2 * (a 0 ^ 2 + b θ ^ 2) -
    (1 / 2) * (∫ t in φ..χ, Acute.Fn.crossX θ (a t) (b t) (deriv a t) (deriv b t)) +
    (1 / 2) * (1 - a φ) * Acute.Fn.kapA θ (a φ) (b φ) -
    (1 / 2) * (∫ t in φ..θ, (deriv p t ^ 2 - p t ^ 2)) -
    (1 / 2) * (1 - b χ) * thm962kapB θ (a χ) (b χ) -
    (1 / 2) * (∫ t in (0:ℝ)..χ, (deriv r t ^ 2 - r t ^ 2))

/-- A function `G(t, p(t), q(t), r(t), w(t))` with `G` continuous and `p, q, r, w` measurable and
bounded is interval integrable on `[lo, hi]`. -/
theorem thm962_intervalIntegrable {lo hi : ℝ} (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (hG : Continuous G)
    {p q r w : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q) (hr : Measurable r)
    (hw : Measurable w) (M : ℝ) (hpM : ∀ t, |p t| ≤ M) (hqM : ∀ t, |q t| ≤ M)
    (hrM : ∀ t, |r t| ≤ M) (hwM : ∀ t, |w t| ≤ M) :
    IntervalIntegrable (fun t => G (t, p t, q t, r t, w t)) volume lo hi := by
  have key : ∀ {e f : ℝ}, e ≤ f →
      IntervalIntegrable (fun t => G (t, p t, q t, r t, w t)) volume e f := by
    intro e f hef
    have hK : IsCompact (Icc e f ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ
        Icc (-M) M)))) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
        (isCompact_Icc.prod isCompact_Icc)))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hef]
    refine IntegrableOn.of_bound measure_Icc_lt_top ?_ C ?_
    · exact (hG.measurable.comp
        (measurable_id.prodMk (hp.prodMk (hq.prodMk (hr.prodMk hw))))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ fun t ht =>
        hC _ ⟨ht, abs_le.1 (hpM t), abs_le.1 (hqM t), abs_le.1 (hrM t), abs_le.1 (hwM t)⟩
  rcases le_total lo hi with h | h
  · exact key h
  · exact (key h).symm

/-- An integrand that is a.e. a quadratic polynomial in `λ` with integrable coefficients
integrates to the same polynomial. -/
theorem thm962_integral_quad {lo hi l : ℝ} {F P0 P1 P2 : ℝ → ℝ}
    (hF : ∀ᵐ t ∂volume, t ∈ Ι lo hi → F t = P0 t + l * P1 t + l ^ 2 * P2 t)
    (i0 : IntervalIntegrable P0 volume lo hi) (i1 : IntervalIntegrable P1 volume lo hi)
    (i2 : IntervalIntegrable P2 volume lo hi) :
    ∫ t in lo..hi, F t =
      (∫ t in lo..hi, P0 t) + l * (∫ t in lo..hi, P1 t) + l ^ 2 * ∫ t in lo..hi, P2 t := by
  rw [intervalIntegral.integral_congr_ae hF, intervalIntegral.integral_add
    (i0.add (i1.const_mul l)) (i2.const_mul (l ^ 2)),
    intervalIntegral.integral_add i0 (i1.const_mul l), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- `w × w' = Fn.crossX θ (x + 1) (y + 1) x' y'` (the quadratic part of `q × q'`). -/
theorem thm962_W_eq (hs : sin θ ≠ 0) (x y : ℝ → ℝ) (t : ℝ) :
    W θ x y t = Acute.Fn.crossX θ (x t + 1) (y t + 1) (deriv x t) (deriv y t) := by
  simp only [W, Acute.Fn.crossX, Acute.Fn.kapA]
  field_simp
  linear_combination (-(x t ^ 2)) * sin_sq_add_cos_sq θ

/-- The linear part of `q × q'`. -/
def thm962CrossLin (θ a b ap bp x y xp yp : ℝ) : ℝ :=
  2 * (a - 1) * x + (a - 1) * ((yp - cos θ * xp) / sin θ) + x * ((bp - cos θ * ap) / sin θ) -
    Acute.Fn.kapA θ a b * xp - (y - cos θ * x) / sin θ * ap +
    2 * Acute.Fn.kapA θ a b * ((y - cos θ * x) / sin θ)

theorem thm962_crossX_expand (θ a b ap bp x y xp yp l : ℝ) :
    Acute.Fn.crossX θ (a + l * x) (b + l * y) (ap + l * xp) (bp + l * yp) =
      Acute.Fn.crossX θ a b ap bp + l * thm962CrossLin θ a b ap bp x y xp yp +
        l ^ 2 * Acute.Fn.crossX θ (x + 1) (y + 1) xp yp := by
  simp only [Acute.Fn.crossX, Acute.Fn.kapA, thm962CrossLin]
  ring

/-- **The second variation (Theorem 9.6.2).** Along `x_λ = (a + λ x, b + λ y, p + λ ϖ, r + λ ϱ)`
with Lipschitz data, the expression of Proposition 9.6.1 is a quadratic polynomial
`Q(x_0) + B λ − ½ N λ²` with `N = thm962NQ`. -/
theorem thm962_second_variation (hs : sin θ ≠ 0) {a b p r x y ϖ ϱ : ℝ → ℝ}
    {La Lb Lp' Lr' : NNReal} (ha : LipschitzWith La a) (hb : LipschitzWith Lb b)
    (hp' : LipschitzWith Lp' p) (hr' : LipschitzWith Lr' r) (hx : LipschitzWith Lx x)
    (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ) (hr : LipschitzWith Lr ϱ) :
    ∃ B : ℝ, ∀ l : ℝ,
      thm962Q θ φ χ (fun t => a t + l * x t) (fun t => b t + l * y t)
          (fun t => p t + l * ϖ t) (fun t => r t + l * ϱ t) =
        thm962Q θ φ χ a b p r + B * l - (1 / 2) * thm962NQ θ φ χ x y ϖ ϱ * l ^ 2 := by
  have h0 := La.2; have h1 := Lb.2; have h2 := Lp'.2; have h3 := Lr'.2
  have h4 := Lx.2; have h5 := Ly.2; have h6 := Lp.2; have h7 := Lr.2
  set M : ℝ := La + Lb + Lp' + Lr' + Lx + Ly + Lp + Lr
  have bd : ∀ {f : ℝ → ℝ} {L : NNReal}, LipschitzWith L f → (L : ℝ) ≤ M →
      ∀ t, |deriv f t| ≤ M := fun hf hL t => (abs_deriv_le hf t).trans hL
  have dA := bd ha (by simp only [M]; linarith)
  have dB := bd hb (by simp only [M]; linarith)
  have dP := bd hp' (by simp only [M]; linarith)
  have dR := bd hr' (by simp only [M]; linarith)
  have dX := bd hx (by simp only [M]; linarith)
  have dY := bd hy (by simp only [M]; linarith)
  have dϖ := bd hp (by simp only [M]; linarith)
  have dϱ := bd hr (by simp only [M]; linarith)
  have ca := ha.continuous; have cb := hb.continuous; have cp := hp'.continuous
  have cr := hr'.continuous; have cx := hx.continuous; have cy := hy.continuous
  have cϖ := hp.continuous; have cϱ := hr.continuous
  have mA := measurable_deriv a; have mB := measurable_deriv b
  have mX := measurable_deriv x; have mY := measurable_deriv y
  have mP := measurable_deriv p; have mR := measurable_deriv r
  have mϖ := measurable_deriv ϖ; have mϱ := measurable_deriv ϱ
  -- integrability of all coefficients
  have II : ∀ {lo hi : ℝ} (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ), Continuous G →
      IntervalIntegrable (fun t => G (t, deriv a t, deriv b t, deriv x t, deriv y t)) volume lo hi :=
    fun G hG => thm962_intervalIntegrable G hG mA mB mX mY M dA dB dX dY
  have IIp : ∀ {lo hi : ℝ} (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ), Continuous G →
      IntervalIntegrable (fun t => G (t, deriv p t, deriv ϖ t, deriv r t, deriv ϱ t)) volume lo hi :=
    fun G hG => thm962_intervalIntegrable G hG mP mϖ mR mϱ M dP dϖ dR dϱ
  -- the four integrals
  have e1 : ∀ l : ℝ, ∫ t in (0:ℝ)..θ, ((a t + l * x t) ^ 2 - deriv (fun t => a t + l * x t) t ^ 2 +
      (b t + l * y t) ^ 2 - deriv (fun t => b t + l * y t) t ^ 2) =
      (∫ t in (0:ℝ)..θ, (a t ^ 2 - deriv a t ^ 2 + b t ^ 2 - deriv b t ^ 2)) +
        l * (∫ t in (0:ℝ)..θ, (2 * (a t * x t - deriv a t * deriv x t) +
          2 * (b t * y t - deriv b t * deriv y t))) +
        l ^ 2 * ∫ t in (0:ℝ)..θ, (x t ^ 2 - deriv x t ^ 2 + y t ^ 2 - deriv y t ^ 2) := by
    intro l
    refine thm962_integral_quad ?_
      (II (fun q => a q.1 ^ 2 - q.2.1 ^ 2 + b q.1 ^ 2 - q.2.2.1 ^ 2) (by fun_prop))
      (II (fun q => 2 * (a q.1 * x q.1 - q.2.1 * q.2.2.2.1) +
        2 * (b q.1 * y q.1 - q.2.2.1 * q.2.2.2.2)) (by fun_prop))
      (II (fun q => x q.1 ^ 2 - q.2.2.2.1 ^ 2 + y q.1 ^ 2 - q.2.2.2.2 ^ 2) (by fun_prop))
    filter_upwards [ha.ae_differentiableAt, hb.ae_differentiableAt, hx.ae_differentiableAt,
      hy.ae_differentiableAt] with t g1 g2 g3 g4 _
    rw [deriv_fun_add g1 (g3.const_mul l), deriv_fun_add g2 (g4.const_mul l),
      deriv_const_mul _ g3, deriv_const_mul _ g4]
    ring
  have e2 : ∀ l : ℝ, ∫ t in φ..χ, Acute.Fn.crossX θ (a t + l * x t) (b t + l * y t)
      (deriv (fun t => a t + l * x t) t) (deriv (fun t => b t + l * y t) t) =
      (∫ t in φ..χ, Acute.Fn.crossX θ (a t) (b t) (deriv a t) (deriv b t)) +
        l * (∫ t in φ..χ, thm962CrossLin θ (a t) (b t) (deriv a t) (deriv b t) (x t) (y t)
          (deriv x t) (deriv y t)) +
        l ^ 2 * ∫ t in φ..χ, W θ x y t := by
    intro l
    refine thm962_integral_quad ?_
      (II (fun q => Acute.Fn.crossX θ (a q.1) (b q.1) q.2.1 q.2.2.1)
        (by unfold Acute.Fn.crossX Acute.Fn.kapA; fun_prop))
      (II (fun q => thm962CrossLin θ (a q.1) (b q.1) q.2.1 q.2.2.1 (x q.1) (y q.1) q.2.2.2.1
        q.2.2.2.2) (by unfold thm962CrossLin Acute.Fn.kapA; fun_prop))
      (II (fun q => Acute.Fn.crossX θ (x q.1 + 1) (y q.1 + 1) q.2.2.2.1 q.2.2.2.2)
        (by unfold Acute.Fn.crossX Acute.Fn.kapA; fun_prop) |>.congr
        (fun t _ => (thm962_W_eq hs x y t).symm))
    filter_upwards [ha.ae_differentiableAt, hb.ae_differentiableAt, hx.ae_differentiableAt,
      hy.ae_differentiableAt] with t g1 g2 g3 g4 _
    rw [deriv_fun_add g1 (g3.const_mul l), deriv_fun_add g2 (g4.const_mul l),
      deriv_const_mul _ g3, deriv_const_mul _ g4, thm962_crossX_expand, thm962_W_eq hs]
  have e3 : ∀ l : ℝ, ∫ t in φ..θ, (deriv (fun t => p t + l * ϖ t) t ^ 2 - (p t + l * ϖ t) ^ 2) =
      (∫ t in φ..θ, (deriv p t ^ 2 - p t ^ 2)) +
        l * (∫ t in φ..θ, (2 * (deriv p t * deriv ϖ t - p t * ϖ t))) +
        l ^ 2 * ∫ t in φ..θ, (deriv ϖ t ^ 2 - ϖ t ^ 2) := by
    intro l
    refine thm962_integral_quad ?_
      (IIp (fun q => q.2.1 ^ 2 - p q.1 ^ 2) (by fun_prop))
      (IIp (fun q => 2 * (q.2.1 * q.2.2.1 - p q.1 * ϖ q.1)) (by fun_prop))
      (IIp (fun q => q.2.2.1 ^ 2 - ϖ q.1 ^ 2) (by fun_prop))
    filter_upwards [hp'.ae_differentiableAt, hp.ae_differentiableAt] with t g1 g2 _
    rw [deriv_fun_add g1 (g2.const_mul l), deriv_const_mul _ g2]
    ring
  have e4 : ∀ l : ℝ, ∫ t in (0:ℝ)..χ,
      (deriv (fun t => r t + l * ϱ t) t ^ 2 - (r t + l * ϱ t) ^ 2) =
      (∫ t in (0:ℝ)..χ, (deriv r t ^ 2 - r t ^ 2)) +
        l * (∫ t in (0:ℝ)..χ, (2 * (deriv r t * deriv ϱ t - r t * ϱ t))) +
        l ^ 2 * ∫ t in (0:ℝ)..χ, (deriv ϱ t ^ 2 - ϱ t ^ 2) := by
    intro l
    refine thm962_integral_quad ?_
      (IIp (fun q => q.2.2.2.1 ^ 2 - r q.1 ^ 2) (by fun_prop))
      (IIp (fun q => 2 * (q.2.2.2.1 * q.2.2.2.2 - r q.1 * ϱ q.1)) (by fun_prop))
      (IIp (fun q => q.2.2.2.2 ^ 2 - ϱ q.1 ^ 2) (by fun_prop))
    filter_upwards [hr'.ae_differentiableAt, hr.ae_differentiableAt] with t g1 g2 _
    rw [deriv_fun_add g1 (g2.const_mul l), deriv_const_mul _ g2]
    ring
  have ix2 : ∫ t in (0:ℝ)..θ, (x t ^ 2 - deriv x t ^ 2 + y t ^ 2 - deriv y t ^ 2) =
      -((∫ t in (0:ℝ)..θ, (deriv x t ^ 2 - x t ^ 2)) +
        ∫ t in (0:ℝ)..θ, (deriv y t ^ 2 - y t ^ 2)) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_E hx 0 θ)
      (intervalIntegrable_E hy 0 θ), ← intervalIntegral.integral_neg]
    congr 1; funext t; ring
  refine ⟨(1 / 2) * (∫ t in (0:ℝ)..θ, (2 * (a t * x t - deriv a t * deriv x t) +
      2 * (b t * y t - deriv b t * deriv y t))) +
      cos θ / sin θ * (a 0 * x 0 + b θ * y θ) -
      (1 / 2) * (∫ t in φ..χ, thm962CrossLin θ (a t) (b t) (deriv a t) (deriv b t) (x t) (y t)
        (deriv x t) (deriv y t)) +
      (1 / 2) * ((1 - a φ) * ((y φ - cos θ * x φ) / sin θ) - x φ * Acute.Fn.kapA θ (a φ) (b φ)) -
      (1 / 2) * (∫ t in φ..θ, (2 * (deriv p t * deriv ϖ t - p t * ϖ t))) -
      (1 / 2) * ((1 - b χ) * ((cos θ * y χ - x χ) / sin θ) - y χ * thm962kapB θ (a χ) (b χ)) -
      (1 / 2) * (∫ t in (0:ℝ)..χ, (2 * (deriv r t * deriv ϱ t - r t * ϱ t))), fun l => ?_⟩
  simp only [thm962Q]
  rw [e1 l, e2 l, e3 l, e4 l, ix2]
  simp only [thm962NQ, Acute.Fn.kapA, thm962kapB]
  ring

/-- **Theorem 9.6.2**, the second derivative: `−d²/dλ² Q_θ(x_λ) = N` at every `λ`. -/
theorem thm962_deriv2 (hs : sin θ ≠ 0) {a b p r x y ϖ ϱ : ℝ → ℝ}
    {La Lb Lp' Lr' : NNReal} (ha : LipschitzWith La a) (hb : LipschitzWith Lb b)
    (hp' : LipschitzWith Lp' p) (hr' : LipschitzWith Lr' r) (hx : LipschitzWith Lx x)
    (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ) (hr : LipschitzWith Lr ϱ) (l : ℝ) :
    HasDerivAt (deriv fun l => thm962Q θ φ χ (fun t => a t + l * x t) (fun t => b t + l * y t)
        (fun t => p t + l * ϖ t) (fun t => r t + l * ϱ t))
      (-thm962NQ θ φ χ x y ϖ ϱ) l := by
  obtain ⟨B, hB⟩ := thm962_second_variation (φ := φ) (χ := χ) hs ha hb hp' hr' hx hy hp hr
  set N := thm962NQ θ φ χ x y ϖ ϱ
  have hF : (fun l => thm962Q θ φ χ (fun t => a t + l * x t) (fun t => b t + l * y t)
      (fun t => p t + l * ϖ t) (fun t => r t + l * ϱ t)) =
      fun l => thm962Q θ φ χ a b p r + B * l - (1 / 2) * N * l ^ 2 := funext hB
  have hd : ∀ l : ℝ, HasDerivAt (fun l => thm962Q θ φ χ a b p r + B * l - (1 / 2) * N * l ^ 2)
      (B - N * l) l := fun l => by
    have := (((hasDerivAt_id l).const_mul B).const_add (thm962Q θ φ χ a b p r)).sub
      (((hasDerivAt_id l).pow 2).const_mul ((1 / 2) * N))
    refine this.congr_deriv ?_
    simp
    ring
  have hD : deriv (fun l => thm962Q θ φ χ (fun t => a t + l * x t) (fun t => b t + l * y t)
      (fun t => p t + l * ϖ t) (fun t => r t + l * ϱ t)) = fun l => B - N * l := by
    rw [hF]; funext l; exact (hd l).deriv
  rw [hD]
  have := ((hasDerivAt_id l).const_mul N).const_sub B
  refine this.congr_deriv ?_
  simp

/-- **Theorem 9.6.2**, as printed: for `0 < φ < χ < θ < π`, two sets of Lipschitz support data
`(aᵢ, bᵢ, pᵢ, rᵢ)` with the end conditions (9.3), the linear interpolation `x_λ` and every split
`m ∈ [φ, χ]`, `−d²/dλ² Q_θ(x_λ) = ∫_φ^m ξ² + ∫_m^χ η² + Σ_m` at every `λ`, with `x = a₁ − a₀`,
`y = b₁ − b₀`, `ϖ = p₁ − p₀`, `ϱ = r₁ − r₀`. -/
theorem thm962_data (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    {a₀ b₀ p₀ r₀ a₁ b₁ p₁ r₁ : ℝ → ℝ} {La₀ Lb₀ Lp₀ Lr₀ La₁ Lb₁ Lp₁ Lr₁ : NNReal}
    (ha₀ : LipschitzWith La₀ a₀) (hb₀ : LipschitzWith Lb₀ b₀) (hp₀ : LipschitzWith Lp₀ p₀)
    (hr₀ : LipschitzWith Lr₀ r₀) (ha₁ : LipschitzWith La₁ a₁) (hb₁ : LipschitzWith Lb₁ b₁)
    (hp₁ : LipschitzWith Lp₁ p₁) (hr₁ : LipschitzWith Lr₁ r₁)
    (e₀ : a₀ θ = 1 ∧ b₀ 0 = 1 ∧ p₀ φ = 1 - a₀ φ ∧ p₀ θ = 0 ∧ r₀ χ = 1 - b₀ χ ∧ r₀ 0 = 0)
    (e₁ : a₁ θ = 1 ∧ b₁ 0 = 1 ∧ p₁ φ = 1 - a₁ φ ∧ p₁ θ = 0 ∧ r₁ χ = 1 - b₁ χ ∧ r₁ 0 = 0)
    {m : ℝ} (hm : m ∈ Icc φ χ) (l : ℝ) :
    HasDerivAt (deriv fun l => thm962Q θ φ χ (fun t => a₀ t + l * (a₁ t - a₀ t))
        (fun t => b₀ t + l * (b₁ t - b₀ t)) (fun t => p₀ t + l * (p₁ t - p₀ t))
        (fun t => r₀ t + l * (r₁ t - r₀ t)))
      (-((∫ t in φ..m, (((b₁ t - b₀ t) - cos θ * (a₁ t - a₀ t)) / sin θ -
            deriv (fun t => a₁ t - a₀ t) t) ^ 2) +
        (∫ t in m..χ, (deriv (fun t => b₁ t - b₀ t) t +
            ((a₁ t - a₀ t) - cos θ * (b₁ t - b₀ t)) / sin θ) ^ 2) +
        thm962Sigma θ φ χ m (fun t => a₁ t - a₀ t) (fun t => b₁ t - b₀ t)
          (fun t => p₁ t - p₀ t) (fun t => r₁ t - r₀ t))) l := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθ).ne'
  obtain ⟨a0θ, b00, p0φ, p0θ, r0χ, r00⟩ := e₀
  obtain ⟨a1θ, b10, p1φ, p1θ, r1χ, r10⟩ := e₁
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := thm962 hφ0 hφχ hχθ hθ (ha₁.sub ha₀) (hb₁.sub hb₀)
    (hp₁.sub hp₀) (hr₁.sub hr₀) (x := fun t => a₁ t - a₀ t) (y := fun t => b₁ t - b₀ t)
    (ϖ := fun t => p₁ t - p₀ t) (ϱ := fun t => r₁ t - r₀ t)
    (by simp [a0θ, a1θ]) (by simp [b00, b10]) (by simp [p0θ, p1θ])
    (by simp only [p0φ, p1φ]; ring) (by simp [r00, r10]) (by simp only [r0χ, r1χ]; ring) hm
  rw [← h]
  exact thm962_deriv2 hs ha₀ hb₀ hp₀ hr₀ (ha₁.sub ha₀) (hb₁.sub hb₀) (hp₁.sub hp₀)
    (hr₁.sub hr₀) l

end AngledSofa.Paper
