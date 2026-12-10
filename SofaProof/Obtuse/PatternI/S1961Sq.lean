import SofaProof.Acute.Conc96Squares
import SofaProof.Acute.Eq12Five

/-!
# Theorem 9.6.2 for every `0 < θ < π` and every split `m` (real analysis)

The paper states the sum of squares (9.4) of **Theorem 9.6.2** for `0 < φ < χ < θ < π` and
every split `m ∈ [φ, χ]`. The acute files (`Acute/Conc96Squares.lean`) prove it for
`θ ≤ π/2` at the split `m = φ`. This file removes both restrictions, for `χ = θ − φ`.

* `integral_E_singR'`, `integral_E_singL'`: **(8.8)** up to a simple zero of `D` on an interval
  of length `< π` (the acute versions need length `≤ π/2`). We split off a regular piece.
* `integral_core_eq_al`: **(8.7) in the `α` frame**: with `ξ = z_α − x'`, `z_α = (y − c x)/s`,
  `∫ (x'² − x² + w × w') = ∫ ξ² + [x z_α]`.
* `sosSquaresM`, `sosS_eq_m`: **Theorem 9.6.2**, (9.4) at the split `m`: the quadratic
  expression `Sq.sosS` equals `∫_φ^m ξ² + ∫_m^χ η² + Σ_m`, where `Σ_m` collects the outer
  squares and the height term `s w₂(m)²/(sin m sin(θ − m))` (`Sq.sosHeight θ m`).
* `sosS_nonneg'`, `sosS_ge_arms`, `coreSquaresVanish_of_sosS_eq_zero`: the consequences used in
  Corollaries 19.3.1, 19.3.5 and 9.6.3.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.SqI

open Real Set MeasureTheory Filter Topology
open AngledSofa.Acute.Conc96.Sq
open scoped Interval

variable {p : ℝ → ℝ} {L : NNReal}

/-! ## (8.8) up to a zero of `D`, on intervals of length `< π` -/

/-- Up to the zero `t = c` of `D = sin(c − t)`, where `p(c) = 0`, for `c − a < π`. -/
theorem integral_E_singR' (hp : LipschitzWith L p) {a c : ℝ} (hac : a < c) (hca : c - a < π)
    (hpc : p c = 0) :
    IntervalIntegrable (fun t => (deriv p t + p t * gR c t) ^ 2) volume a c ∧
    ∫ t in a..c, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in a..c, (deriv p t + p t * gR c t) ^ 2) + gR c a * p a ^ 2 := by
  have hpi := pi_pos
  set b := max a (c - π / 2) with hb
  have hab : a ≤ b := le_max_left _ _
  have hbc : b < c := max_lt hac (by linarith)
  have hcb : c - b ≤ π / 2 := by have := le_max_right a (c - π / 2); linarith
  obtain ⟨i1, e1⟩ := integral_E_regR hp hab hbc hca
  obtain ⟨i2, e2⟩ := integral_E_singR hp hbc hcb hpc
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_E hp a b)
    (intervalIntegrable_E hp b c), ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    e1, e2]
  ring

/-- Up to the zero `t = c` of `D = sin(t − c)`, where `p(c) = 0`, for `b − c < π`. -/
theorem integral_E_singL' (hp : LipschitzWith L p) {b c : ℝ} (hcb : c < b) (hbc : b - c < π)
    (hpc : p c = 0) :
    IntervalIntegrable (fun t => (deriv p t - p t * gL c t) ^ 2) volume c b ∧
    ∫ t in c..b, (deriv p t ^ 2 - p t ^ 2) =
      (∫ t in c..b, (deriv p t - p t * gL c t) ^ 2) + gL c b * p b ^ 2 := by
  have hpi := pi_pos
  set a := min b (c + π / 2) with ha
  have hab : a ≤ b := min_le_left _ _
  have hca : c < a := lt_min hcb (by linarith)
  have hac : a - c ≤ π / 2 := by have := min_le_right b (c + π / 2); linarith
  obtain ⟨i1, e1⟩ := integral_E_singL hp hca hac hpc
  obtain ⟨i2, e2⟩ := integral_E_regL hp hab hca hbc
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_E hp c a)
    (intervalIntegrable_E hp a b), ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    e1, e2]
  ring

/-! ## (8.7) in the `α` frame -/

/-- **(8.7) in the `α` frame**, integrated: with `ξ = (y − c x)/s − x'` and `z_α = (y − c x)/s`,
`∫ (x'² − x² + w × w') = ∫ ξ² + [x z_α]`. -/
theorem integral_core_eq_al {θ : ℝ} (hs : sin θ ≠ 0) {x y : ℝ → ℝ} {Lx Ly : NNReal}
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

/-! ## Theorem 9.6.2 at an arbitrary split -/

section SumOfSquares

variable (θ φ m : ℝ) (x y ϖ ϱ : ℝ → ℝ)

/-- The squares of (9.4) at the split `m` (with `χ = θ − φ`): the arm squares `ξ²` on `[φ, m]`
and `η²` on `[m, χ]`, and the outer squares `(x' + x cot(θ − t))²` on `[0, φ] ∪ [m, θ]`,
`(y' − y cot t)²` on `[0, m] ∪ [χ, θ]`, `(ϖ' + ϖ cot(θ − t))²` on `[φ, θ]` and
`(ϱ' − ϱ cot t)²` on `[0, χ]`. -/
def sosSquaresM : ℝ :=
  (∫ t in φ..m, ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) +
    (∫ t in m..(θ - φ), (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) +
    (∫ t in (0:ℝ)..φ, (deriv x t + x t * gR θ t) ^ 2) +
    (∫ t in m..θ, (deriv x t + x t * gR θ t) ^ 2) +
    (∫ t in (0:ℝ)..m, (deriv y t - y t * gL 0 t) ^ 2) +
    (∫ t in (θ - φ)..θ, (deriv y t - y t * gL 0 t) ^ 2) +
    (∫ t in φ..θ, (deriv ϖ t + ϖ t * gR θ t) ^ 2) +
    (∫ t in (0:ℝ)..(θ - φ), (deriv ϱ t - ϱ t * gL 0 t) ^ 2)

variable {Lx Ly Lp Lr : NNReal}

variable {θ φ m x y ϖ ϱ}

/-- **Theorem 9.6.2** (the sum of squares (9.4)) for `0 < θ < π`, `0 < φ < θ/2`, `χ = θ − φ`
and every split `m ∈ [φ, χ]`, for Lipschitz data with the end conditions (9.3):
`x(θ) = y(0) = 0`, `ϖ(θ) = 0`, `ϖ(φ) = −x(φ)`, `ϱ(0) = 0`, `ϱ(χ) = −y(χ)`. The two arm
squares are integrable, and `sosS = sosSquaresM + Σ_m` with the height term
`Σ_m = Sq.sosHeight θ m x y`. -/
theorem sosS_eq_m (hθ0 : 0 < θ) (hθ1 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hm : m ∈ Icc φ (θ - φ))
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ)) :
    IntervalIntegrable (fun t => ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) volume φ m ∧
    IntervalIntegrable (fun t => (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) volume m
      (θ - φ) ∧
    sosS θ φ x y ϖ ϱ = sosSquaresM θ φ m x y ϖ ϱ + sosHeight θ m x y := by
  have hpi := pi_pos
  obtain ⟨hm1, hm2⟩ := hm
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne'
  obtain ⟨-, ex1⟩ := integral_E_regR hx (a := 0) (b := φ) (c := θ) hφ0.le (by linarith)
    (by linarith)
  obtain ⟨-, ex2⟩ := integral_E_singR' hx (a := m) (c := θ) (by linarith) (by linarith) hxθ
  obtain ⟨ixc, exc⟩ := integral_core_eq_al hs hx hy (a := φ) (b := m)
  obtain ⟨-, ey1⟩ := integral_E_singL' hy (c := 0) (b := m) (by linarith) (by linarith) hy0
  obtain ⟨iyc, eyc⟩ := integral_core_eq hs hx hy (a := m) (b := θ - φ)
  obtain ⟨-, ey2⟩ := integral_E_regL hy (a := θ - φ) (b := θ) (c := 0) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨-, ep⟩ := integral_E_singR' hp (a := φ) (c := θ) (by linarith) (by linarith) hpθ
  obtain ⟨-, er⟩ := integral_E_singL' hr (c := 0) (b := θ - φ) (by linarith) (by linarith) hr0
  refine ⟨ixc, iyc, ?_⟩
  have iEx := intervalIntegrable_E hx
  have iEy := intervalIntegrable_E hy
  have iW := intervalIntegrable_W (θ := θ) hx hy
  have sx : ∫ t in (0:ℝ)..θ, (deriv x t ^ 2 - x t ^ 2) =
      (∫ t in (0:ℝ)..φ, (deriv x t ^ 2 - x t ^ 2)) + (∫ t in φ..m, (deriv x t ^ 2 - x t ^ 2)) +
        ∫ t in m..θ, (deriv x t ^ 2 - x t ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iEx 0 φ) (iEx φ m),
      intervalIntegral.integral_add_adjacent_intervals (iEx 0 m) (iEx m θ)]
  have sy : ∫ t in (0:ℝ)..θ, (deriv y t ^ 2 - y t ^ 2) =
      (∫ t in (0:ℝ)..m, (deriv y t ^ 2 - y t ^ 2)) +
        (∫ t in m..(θ - φ), (deriv y t ^ 2 - y t ^ 2)) +
        ∫ t in (θ - φ)..θ, (deriv y t ^ 2 - y t ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iEy 0 m) (iEy m (θ - φ)),
      intervalIntegral.integral_add_adjacent_intervals (iEy 0 (θ - φ)) (iEy (θ - φ) θ)]
  have sW : ∫ t in φ..(θ - φ), W θ x y t =
      (∫ t in φ..m, W θ x y t) + ∫ t in m..(θ - φ), W θ x y t :=
    (intervalIntegral.integral_add_adjacent_intervals (iW φ m) (iW m (θ - φ))).symm
  have cx : ∫ t in φ..m, (deriv x t ^ 2 - x t ^ 2 + W θ x y t) =
      (∫ t in φ..m, (deriv x t ^ 2 - x t ^ 2)) + ∫ t in φ..m, W θ x y t :=
    intervalIntegral.integral_add (iEx φ m) (iW φ m)
  have cy : ∫ t in m..(θ - φ), (deriv y t ^ 2 - y t ^ 2 + W θ x y t) =
      (∫ t in m..(θ - φ), (deriv y t ^ 2 - y t ^ 2)) + ∫ t in m..(θ - φ), W θ x y t :=
    intervalIntegral.integral_add (iEy m (θ - φ)) (iW m (θ - φ))
  have g1 : gR θ 0 = cos θ / sin θ := by simp [gR]
  have g2 : gL 0 θ = cos θ / sin θ := by simp [gL]
  rw [g1] at ex1
  rw [g2] at ey2
  rw [hpφ, neg_sq] at ep
  rw [hrχ, neg_sq] at er
  unfold sosS sosSquaresM sosHeight
  rw [sx, sy, sW]
  linarith

/-- The height term `Σ_m = s w₂(m)²/(sin m sin(θ − m))` is nonnegative for `0 < m < θ < π`. -/
theorem sosHeight_nonneg' (hθ1 : θ < π) (hm0 : 0 < m) (hmθ : m < θ) :
    0 ≤ sosHeight θ m x y := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (hm0.trans hmθ) hθ1
  have h1 : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith)
  have h2 : 0 < sin (θ - m) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hmul := sosHeight_mul θ m x y hs.ne' h1.ne' h2.ne'
  have hd : 0 < sin m * sin (θ - m) * sin θ := by positivity
  by_contra hneg
  rw [not_le] at hneg
  have : sosHeight θ m x y * (sin m * sin (θ - m) * sin θ) < 0 := mul_neg_of_neg_of_pos hneg hd
  rw [hmul] at this
  linarith [sq_nonneg (x m * sin m + y m * sin (θ - m))]

/-- The outer squares and the height term are nonnegative: `sosS ≥ ∫_φ^m ξ² + ∫_m^χ η²`. -/
theorem sosS_ge_arms (hθ0 : 0 < θ) (hθ1 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hm : m ∈ Icc φ (θ - φ))
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ)) :
    (∫ t in φ..m, ((y t - cos θ * x t) / sin θ - deriv x t) ^ 2) +
        (∫ t in m..(θ - φ), (deriv y t + (x t - cos θ * y t) / sin θ) ^ 2) ≤
      sosS θ φ x y ϖ ϱ := by
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨-, -, he⟩ := sosS_eq_m hθ0 hθ1 hφ0 hφθ ⟨hm1, hm2⟩ hx hy hp hr hxθ hy0 hpθ hpφ hr0 hrχ
  rw [he]
  have := sosHeight_nonneg' (x := x) (y := y) hθ1 (hφ0.trans_le hm1) (by linarith)
  unfold sosSquaresM
  have := integral_sq_nonneg (f := fun t => deriv x t + x t * gR θ t) hφ0.le
  have := integral_sq_nonneg (f := fun t => deriv x t + x t * gR θ t) (a := m) (b := θ)
    (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) (a := 0) (b := m)
    (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) (a := θ - φ) (b := θ)
    (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv ϖ t + ϖ t * gR θ t) (a := φ) (b := θ)
    (by linarith)
  have := integral_sq_nonneg (f := fun t => deriv ϱ t - ϱ t * gL 0 t) (a := 0) (b := θ - φ)
    (by linarith)
  linarith

/-- **Theorem 9.6.2** (nonnegativity of the negative second variation), `0 < θ < π`. -/
theorem sosS_nonneg' (hθ0 : 0 < θ) (hθ1 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ)) :
    0 ≤ sosS θ φ x y ϖ ϱ := by
  have h := sosS_ge_arms (m := φ) hθ0 hθ1 hφ0 hφθ ⟨le_rfl, by linarith⟩ hx hy hp hr hxθ hy0
    hpθ hpφ hr0 hrχ
  rw [intervalIntegral.integral_same, zero_add] at h
  exact (integral_sq_nonneg (f := fun t => deriv y t + (x t - cos θ * y t) / sin θ)
    (a := φ) (b := θ - φ) (by linarith)).trans h

/-- **Theorem 9.6.2** (equality case), `0 < θ < π`, at the split `m`: if the negative second
variation vanishes, the core squares of (9.4) vanish (`CoreSquaresVanish`, with the
derivatives `deriv x`, `deriv y`). -/
theorem coreSquaresVanish_of_sosS_eq_zero (hθ0 : 0 < θ) (hθ1 : θ < π) (hφ0 : 0 < φ)
    (hφθ : φ < θ / 2) (hm : m ∈ Icc φ (θ - φ))
    (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hp : LipschitzWith Lp ϖ)
    (hr : LipschitzWith Lr ϱ) (hxθ : x θ = 0) (hy0 : y 0 = 0) (hpθ : ϖ θ = 0)
    (hpφ : ϖ φ = -x φ) (hr0 : ϱ 0 = 0) (hrχ : ϱ (θ - φ) = -y (θ - φ))
    (h0 : sosS θ φ x y ϖ ϱ = 0) :
    AngledSofa.Acute.CoreSquaresVanish θ φ m x y (deriv x) (deriv y) := by
  have hpi := pi_pos
  obtain ⟨hm1, hm2⟩ := hm
  have hm0 : 0 < m := hφ0.trans_le hm1
  have hmθ : m < θ := by linarith
  -- integrability of all eight squares
  obtain ⟨i1, -⟩ := integral_core_eq_al (θ := θ) (sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne' hx hy
    (a := φ) (b := m)
  obtain ⟨i2, -⟩ := integral_core_eq (θ := θ) (sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne' hx hy
    (a := m) (b := θ - φ)
  obtain ⟨i3, -⟩ := integral_E_regR hx (a := 0) (b := φ) (c := θ) hφ0.le (by linarith)
    (by linarith)
  obtain ⟨i4, -⟩ := integral_E_singR' hx (a := m) (c := θ) hmθ (by linarith) hxθ
  obtain ⟨i5, -⟩ := integral_E_singL' hy (c := 0) (b := m) hm0 (by linarith) hy0
  obtain ⟨i6, -⟩ := integral_E_regL hy (a := θ - φ) (b := θ) (c := 0) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨-, -, he⟩ := sosS_eq_m hθ0 hθ1 hφ0 hφθ ⟨hm1, hm2⟩ hx hy hp hr hxθ hy0 hpθ hpφ hr0 hrχ
  rw [h0] at he
  have hH := sosHeight_nonneg' (x := x) (y := y) hθ1 hm0 hmθ
  unfold sosSquaresM at he
  have n1 := integral_sq_nonneg (f := fun t => (y t - cos θ * x t) / sin θ - deriv x t) hm1
  have n2 := integral_sq_nonneg (f := fun t => deriv y t + (x t - cos θ * y t) / sin θ)
    (a := m) (b := θ - φ) hm2
  have n3 := integral_sq_nonneg (f := fun t => deriv x t + x t * gR θ t) hφ0.le
  have n4 := integral_sq_nonneg (f := fun t => deriv x t + x t * gR θ t) (a := m) (b := θ)
    hmθ.le
  have n5 := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) (a := 0) (b := m)
    hm0.le
  have n6 := integral_sq_nonneg (f := fun t => deriv y t - y t * gL 0 t) (a := θ - φ) (b := θ)
    (by linarith)
  have n7 := integral_sq_nonneg (f := fun t => deriv ϖ t + ϖ t * gR θ t) (a := φ) (b := θ)
    (by linarith)
  have n8 := integral_sq_nonneg (f := fun t => deriv ϱ t - ϱ t * gL 0 t) (a := 0) (b := θ - φ)
    (by linarith)
  have z1 := ae_eq_zero_of_integral_sq hm1 i1 (by linarith)
  have z2 := ae_eq_zero_of_integral_sq hm2 i2 (by linarith)
  have z3 := ae_eq_zero_of_integral_sq hφ0.le i3 (by linarith)
  have z4 := ae_eq_zero_of_integral_sq hmθ.le i4 (by linarith)
  have z5 := ae_eq_zero_of_integral_sq hm0.le i5 (by linarith)
  have z6 := ae_eq_zero_of_integral_sq (by linarith) i6 (by linarith)
  refine ⟨z1, z2, ?_, ?_, ?_⟩
  · filter_upwards [z3, z4] with t h3 h4 ht
    rcases ht with ht | ht
    · have := h3 ht; simpa [gR] using this
    · have := h4 ht; simpa [gR] using this
  · filter_upwards [z5, z6] with t h5 h6 ht
    rcases ht with ht | ht
    · have := h5 ht; simpa [gL] using this
    · have := h6 ht; simpa [gL] using this
  · have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ1
    have h1 : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith)
    have h2 : 0 < sin (θ - m) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hmul := sosHeight_mul θ m x y hs.ne' h1.ne' h2.ne'
    have hz : sosHeight θ m x y = 0 := by linarith
    rw [hz, zero_mul] at hmul
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hmul.symm

end SumOfSquares

end AngledSofa.Obtuse.PatternI.SqI
