import SofaProof.Acute.ODEMeanSpeed

/-!
# Section 15.1: comparing travel times (Lemma 15.1.1, Corollary 15.1.2, Lemma 15.1.3)

For a motion with acceleration proportional to displacement, with speeds `Y` at distance zero
and `X` at distance one, the squared speed is `V(t)² = Y² + (X² − Y²) t²` (`Vsq`) and the travel
time is `1/M(X, Y) = ∫₀¹ dt / V(t)` (`travelM`).

* `inv_travelM`: the half-angle substitution `t = Y v / D(v²)` of the proof of Lemma 15.1.1,
  `1/M(X, Y) = ∫₀¹ dv / D(v²)` with `D(v²) = (1 − v²)(X + Y)/2 + v² Y`; `travelM_one`:
  `M(z, 1)` is the mean `M(z)` of Lemma 7.4.2 (`Acute.ODE.Mz`).
* **Lemma 15.1.1**: `lemma_15_1_1` collects (15.1) (`geom_le_travelM`, `travelM_le`), (15.2)
  (`harmonic_le_sq_le`) and (15.4) (`Tminus_le`, `le_Tplus`). (15.3): `arc_circ`, `arc_hyp`
  (the squared speeds of the chord coordinates, the travel time `μv`, and the bounds (15.2) for
  `1/(μv)²`, `Hmean_le_sq_le`). (15.5): `travelM_cos`, `travelM_log`, with the hyperbolic case
  `travelM_cosh`. (15.6): `travelM_cos_half`. Homogeneity: `travelM_smul`.
* **Corollary 15.1.2**: `cor_15_1_2` (`0 < z ≤ 1`), `cor_15_1_2_rev` (`z ≥ 1`); (15.8):
  `sin_mul_R1_le`, `le_sinh_mul_R1`.
* **Lemma 15.1.3**: `lemma_15_1_3_setup` (the quadratic relation), `lemma_15_1_3_a`
  (`2b arsinh b < π/2`) and `lemma_15_1_3_b` (`log A / q < α / b`), from the circular lower
  time `R₁` of (15.8) and the hyperbolic chord bound `3v ≤ sinh v + 4 tanh(v/2)`
  (`three_mul_le_sinh`, `sinh_div_cosh_add_one`).

The geometric bound uses the cubic mean of `1/V` as in the paper, with `∫₀¹ dt/V³ = 1/(XY²)`.
The arithmetic bound is Jensen's inequality for `1/D` in the variable `v`, which is equivalent
to the tangent of `M` at one used in the paper.
-/

noncomputable section

namespace AngledSofa

namespace Travel

open Real Set Filter Topology intervalIntegral

/-- The squared speed `V(t)² = Y² + (X² − Y²) t²` at distance `t`. -/
def Vsq (X Y t : ℝ) : ℝ := Y ^ 2 + (X ^ 2 - Y ^ 2) * t ^ 2

/-- The mean speed `M(X, Y)`: `1/M = ∫₀¹ dt / V(t)` (Lemma 15.1.1). -/
def travelM (X Y : ℝ) : ℝ := (∫ t in (0 : ℝ)..1, 1 / sqrt (Vsq X Y t))⁻¹

/-- The denominator `D(v²) = (1 − v²)(X + Y)/2 + v² Y` after the half-angle substitution. -/
def Dv (X Y v : ℝ) : ℝ := (1 - v ^ 2) * (X + Y) / 2 + v ^ 2 * Y

/-- `E = D − 2v² D'`, so that `V = Y E / D` along the substitution. -/
def Ev (X Y v : ℝ) : ℝ := (1 - v ^ 2) * (X + Y) / 2 + v ^ 2 * X

/-- The substitution `t = Y v / D(v²)`. -/
def fv (X Y v : ℝ) : ℝ := Y * v / Dv X Y v

section
variable {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
include hX hY

lemma Dv_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 < Dv X Y v := by
  unfold Dv
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst h; simp; linarith
  · have : 0 < v ^ 2 * Y := by positivity
    have : 0 ≤ (1 - v ^ 2) * (X + Y) / 2 := by have := add_pos hX hY; positivity
    linarith

lemma Ev_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 < Ev X Y v := by
  unfold Ev
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst h; simp; linarith
  · have : 0 < v ^ 2 * X := by positivity
    have : 0 ≤ (1 - v ^ 2) * (X + Y) / 2 := by have := add_pos hX hY; positivity
    linarith

lemma hasDerivAt_fv {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fv X Y) (Y * Ev X Y v / Dv X Y v ^ 2) v := by
  have hD := Dv_pos hX hY hv
  have hd : HasDerivAt (Dv X Y) (v * (Y - X)) v := by
    have := ((((hasDerivAt_pow 2 v).const_sub 1).mul_const (X + Y)).div_const 2).add
      ((hasDerivAt_pow 2 v).mul_const Y)
    refine this.congr_deriv ?_
    push_cast; ring
  have := ((hasDerivAt_id v).const_mul Y).div hd hD.ne'
  refine this.congr_deriv ?_
  unfold Ev Dv
  simp only [id]
  field_simp
  ring

lemma Vsq_fv {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Vsq X Y (fv X Y v) = (Y * Ev X Y v / Dv X Y v) ^ 2 := by
  have hD := Dv_pos hX hY hv
  unfold Vsq fv
  field_simp
  unfold Ev Dv
  ring

/-- **The half-angle substitution** (proof of Lemma 15.1.1): `1/M(X, Y) = ∫₀¹ dv / D(v²)`. -/
theorem inv_travelM : (travelM X Y)⁻¹ = ∫ v in (0 : ℝ)..1, 1 / Dv X Y v := by
  rw [travelM, inv_inv]
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hcont : ContinuousOn (fv X Y) (uIcc 0 1) := by
    rw [h01]; intro v hv
    exact (hasDerivAt_fv hX hY hv).continuousAt.continuousWithinAt
  have key := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (g := fun t => 1 / sqrt (Vsq X Y t)) hcont
    (f' := fun v => Y * Ev X Y v / Dv X Y v ^ 2)
    (fun v hv => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hv
      exact hasDerivAt_fv hX hY (Ioo_subset_Icc_self hv))
    (fun v hv => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hv
      have := Ev_pos hX hY (Ioo_subset_Icc_self hv)
      positivity)
  have hf0 : fv X Y 0 = 0 := by simp [fv]
  have hf1 : fv X Y 1 = 1 := by simp [fv, Dv, hY.ne']
  rw [hf0, hf1] at key
  rw [← key]
  apply integral_congr
  intro v hv
  rw [h01] at hv
  have hD := Dv_pos hX hY hv
  have hE := Ev_pos hX hY hv
  simp only [Function.comp]
  rw [Vsq_fv hX hY hv, sqrt_sq (by positivity)]
  field_simp

lemma Dv_continuousOn : ContinuousOn (fun v => 1 / Dv X Y v) (Icc 0 1) :=
  ContinuousOn.div continuousOn_const (by unfold Dv; fun_prop)
    (fun v hv => (Dv_pos hX hY hv).ne')

lemma Dv_intervalIntegrable :
    IntervalIntegrable (fun v => 1 / Dv X Y v) MeasureTheory.volume 0 1 :=
  (Dv_continuousOn hX hY).intervalIntegrable_of_Icc zero_le_one

lemma travelM_pos : 0 < travelM X Y := by
  have : 0 < (travelM X Y)⁻¹ := by
    rw [inv_travelM hX hY]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (Dv_intervalIntegrable hX hY)
      (fun v hv => one_div_pos.2 (Dv_pos hX hY (Ioo_subset_Icc_self hv))) zero_lt_one
  exact inv_pos.1 this

end


lemma integral_quartic (α β γ : ℝ) :
    ∫ v in (0 : ℝ)..1, (α + β * v ^ 2 + γ * v ^ 4) = α + β / 3 + γ / 5 := by
  have h : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v => α * v + β * v ^ 3 / 3 + γ * v ^ 5 / 5)
      (α + β * v ^ 2 + γ * v ^ 4) v := by
    intro v _
    have := (((hasDerivAt_id v).const_mul α).add (((hasDerivAt_pow 3 v).const_mul β).div_const 3)).add
      (((hasDerivAt_pow 5 v).const_mul γ).div_const 5)
    refine this.congr_deriv ?_
    push_cast; simp; ring
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

section
variable {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
include hX hY

/-- **The lower time bound of (15.4)**: `3/(X + 2Y) ≤ 1/M(X, Y)`, by Jensen's inequality for
the convex function `1/D` (the mean of `D(v²)` is `(X + 2Y)/3`). -/
theorem Tminus_le : 3 / (X + 2 * Y) ≤ (travelM X Y)⁻¹ := by
  rw [inv_travelM hX hY]
  set m := (X + 2 * Y) / 3 with hm
  have hm0 : 0 < m := by positivity
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, (2 / m - (X + Y) / 2 / m ^ 2) + (-(Y - X) / 2 / m ^ 2) * v ^ 2
      + 0 * v ^ 4 ≤ 1 / Dv X Y v := by
    intro v hv
    have hD := Dv_pos hX hY hv
    have e : (2 / m - (X + Y) / 2 / m ^ 2) + (-(Y - X) / 2 / m ^ 2) * v ^ 2 + 0 * v ^ 4 =
        2 / m - Dv X Y v / m ^ 2 := by unfold Dv; field_simp; ring
    rw [e]
    have : 0 ≤ (Dv X Y v - m) ^ 2 / (Dv X Y v * m ^ 2) := by positivity
    have e2 : (Dv X Y v - m) ^ 2 / (Dv X Y v * m ^ 2) = 1 / Dv X Y v - (2 / m - Dv X Y v / m ^ 2) := by
      field_simp; ring
    linarith
  have hmono := integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    (Dv_intervalIntegrable hX hY) hpt
  rw [integral_quartic] at hmono
  have e : 2 / m - (X + Y) / 2 / m ^ 2 + -(Y - X) / 2 / m ^ 2 / 3 + 0 / 5 = 3 / (X + 2 * Y) := by
    rw [hm]; field_simp; ring
  linarith

/-- **The upper time bound of (15.4)**: `1/M(X, Y) ≤ T₊(X, Y) = (4/(X + Y) + 1/Y)/3`, by the
endpoint chord of the convex function `1/D`. -/
theorem le_Tplus : (travelM X Y)⁻¹ ≤ (4 / (X + Y) + 1 / Y) / 3 := by
  rw [inv_travelM hX hY]
  set D₀ := (X + Y) / 2
  have hD₀ : 0 < D₀ := by positivity
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, 1 / Dv X Y v ≤ 1 / D₀ + (1 / Y - 1 / D₀) * v ^ 2 + 0 * v ^ 4 := by
    intro v hv
    have hD := Dv_pos hX hY hv
    have hq0 : 0 ≤ v ^ 2 := sq_nonneg v
    have hq1 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have eD : Dv X Y v = (1 - v ^ 2) * D₀ + v ^ 2 * Y := by unfold Dv; ring
    rw [div_le_iff₀ hD, eD]
    have : (1 / D₀ + (1 / Y - 1 / D₀) * v ^ 2 + 0 * v ^ 4) * ((1 - v ^ 2) * D₀ + v ^ 2 * Y) - 1 =
        v ^ 2 * (1 - v ^ 2) * (D₀ - Y) ^ 2 / (D₀ * Y) := by
      field_simp; ring
    have : 0 ≤ v ^ 2 * (1 - v ^ 2) * (D₀ - Y) ^ 2 / (D₀ * Y) := by
      have : 0 ≤ 1 - v ^ 2 := by linarith
      positivity
    linarith
  have hmono := integral_mono_on zero_le_one (Dv_intervalIntegrable hX hY)
    (by apply Continuous.intervalIntegrable; fun_prop) hpt
  rw [integral_quartic] at hmono
  have e : 1 / D₀ + (1 / Y - 1 / D₀) / 3 + 0 / 5 = (4 / (X + Y) + 1 / Y) / 3 := by
    simp only [D₀]; field_simp; ring
  linarith

/-- **The arithmetic bound of (15.1)**: `M(X, Y) ≤ (X + 2Y)/3`. -/
theorem travelM_le : travelM X Y ≤ (X + 2 * Y) / 3 := by
  have h := Tminus_le hX hY
  have hM := travelM_pos hX hY
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_left h hM.le
  rw [show travelM X Y * ((travelM X Y)⁻¹ * (X + 2 * Y)) = X + 2 * Y by field_simp] at this
  linarith

lemma Vsq_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < Vsq X Y t := by
  unfold Vsq
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have : Y ^ 2 + (X ^ 2 - Y ^ 2) * t ^ 2 = (1 - t ^ 2) * Y ^ 2 + t ^ 2 * X ^ 2 := by ring
  rw [this]
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp; positivity
  · have : 0 < t ^ 2 * X ^ 2 := by positivity
    have : 0 ≤ (1 - t ^ 2) * Y ^ 2 := by positivity
    linarith

omit hX hY in
lemma inv_travelM_def : (travelM X Y)⁻¹ = ∫ t in (0 : ℝ)..1, 1 / sqrt (Vsq X Y t) := by
  rw [travelM, inv_inv]

/-- `∫₀¹ dt / V³ = 1/(X Y²)`, from the antiderivative `t / (Y² V)`. -/
lemma integral_inv_V_cube : ∫ t in (0 : ℝ)..1, (1 / sqrt (Vsq X Y t)) ^ 3 = 1 / (X * Y ^ 2) := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t / (Y ^ 2 * sqrt (Vsq X Y t)))
      ((1 / sqrt (Vsq X Y t)) ^ 3) t := by
    intro t ht
    rw [h01] at ht
    have hV := Vsq_pos hX hY ht
    have hVd : HasDerivAt (Vsq X Y) (2 * (X ^ 2 - Y ^ 2) * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (X ^ 2 - Y ^ 2)).const_add (Y ^ 2)
      refine this.congr_deriv ?_; push_cast; ring
    have hs := (hVd.sqrt hV.ne').const_mul (Y ^ 2)
    have hsq : 0 < sqrt (Vsq X Y t) := sqrt_pos.2 hV
    have := (hasDerivAt_id t).div hs (by positivity)
    refine this.congr_deriv ?_
    have h2 : sqrt (Vsq X Y t) ^ 2 = Vsq X Y t := sq_sqrt hV.le
    simp only [id]
    field_simp
    rw [h2]
    unfold Vsq
    ring
  have hcont : ContinuousOn (fun t => (1 / sqrt (Vsq X Y t)) ^ 3) (Icc 0 1) := by
    apply ContinuousOn.pow
    apply ContinuousOn.div continuousOn_const (by unfold Vsq; fun_prop)
    intro t ht; exact (sqrt_pos.2 (Vsq_pos hX hY ht)).ne'
  rw [integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)]
  have : Vsq X Y 1 = X ^ 2 := by unfold Vsq; ring
  rw [this, sqrt_sq hX.le]
  simp
  field_simp

/-- **The geometric bound of (15.1)**: `M(X, Y)³ ≥ X Y²`, by the cubic mean of the reciprocal
speed. -/
theorem cube_le_travelM_cube : X * Y ^ 2 ≤ travelM X Y ^ 3 := by
  set m := (travelM X Y)⁻¹ with hm
  have hM := travelM_pos hX hY
  have hm0 : 0 < m := inv_pos.2 hM
  have hcont : ContinuousOn (fun t => 1 / sqrt (Vsq X Y t)) (Icc 0 1) :=
    ContinuousOn.div continuousOn_const (by unfold Vsq; fun_prop)
      (fun t ht => (sqrt_pos.2 (Vsq_pos hX hY ht)).ne')
  have hint := hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have hint3 : IntervalIntegrable (fun t => (1 / sqrt (Vsq X Y t)) ^ 3) MeasureTheory.volume 0 1 :=
    (hcont.pow 3).intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, 3 * m ^ 2 * (1 / sqrt (Vsq X Y t)) - 2 * m ^ 3 ≤
      (1 / sqrt (Vsq X Y t)) ^ 3 := by
    intro t _
    have hf : 0 ≤ 1 / sqrt (Vsq X Y t) := by positivity
    nlinarith [mul_nonneg (sq_nonneg (1 / sqrt (Vsq X Y t) - m)) (by linarith :
      0 ≤ 1 / sqrt (Vsq X Y t) + 2 * m)]
  have hc : IntervalIntegrable (fun _ : ℝ => 2 * m ^ 3) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hmono := integral_mono_on zero_le_one ((hint.const_mul (3 * m ^ 2)).sub hc) hint3 hpt
  rw [intervalIntegral.integral_sub (hint.const_mul _) hc,
    intervalIntegral.integral_const_mul, ← inv_travelM_def, ← hm, integral_inv_V_cube hX hY]
    at hmono
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  have hm3 : m ^ 3 ≤ 1 / (X * Y ^ 2) := by nlinarith
  have hMm : travelM X Y * m = 1 := by rw [hm]; field_simp
  have : (travelM X Y * m) ^ 3 = 1 := by rw [hMm]; norm_num
  rw [le_div_iff₀ (by positivity)] at hm3
  have hM3 : 0 < travelM X Y ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm3 hM3.le]

/-- **The geometric bound of (15.1)**: `(X Y²)^{1/3} ≤ M(X, Y)`. -/
theorem geom_le_travelM : (X * Y ^ 2) ^ ((1 : ℝ) / 3) ≤ travelM X Y := by
  have h := cube_le_travelM_cube hX hY
  have hM := travelM_pos hX hY
  calc (X * Y ^ 2) ^ ((1 : ℝ) / 3) ≤ (travelM X Y ^ 3) ^ ((1 : ℝ) / 3) :=
        rpow_le_rpow (by positivity) h (by norm_num)
    _ = travelM X Y := by
        rw [← rpow_natCast, ← rpow_mul hM.le]; norm_num

/-- **(15.2)**: with `A = Y²`, `K = X² − Y²`, the squared mean speed lies between the harmonic
mean `H(A, K) = 3/(2/A + 1/(A + K))` and the arithmetic mean `A + K/3` of the squared speeds. -/
theorem harmonic_le_sq_le :
    3 / (2 / Y ^ 2 + 1 / (Y ^ 2 + (X ^ 2 - Y ^ 2))) ≤ travelM X Y ^ 2 ∧
      travelM X Y ^ 2 ≤ Y ^ 2 + (X ^ 2 - Y ^ 2) / 3 := by
  have hM := travelM_pos hX hY
  have hu := travelM_le hX hY
  have h3 := cube_le_travelM_cube hX hY
  constructor
  · have e : 3 / (2 / Y ^ 2 + 1 / (Y ^ 2 + (X ^ 2 - Y ^ 2))) = 3 * X ^ 2 * Y ^ 2 / (2 * X ^ 2 + Y ^ 2) := by
      rw [show Y ^ 2 + (X ^ 2 - Y ^ 2) = X ^ 2 by ring]
      field_simp
    rw [e]
    set H := 3 * X ^ 2 * Y ^ 2 / (2 * X ^ 2 + Y ^ 2)
    have hH : 0 < H := by positivity
    -- `H³ ≤ X² Y⁴ ≤ M⁶`
    have hH3 : H ^ 3 ≤ X ^ 2 * Y ^ 4 := by
      simp only [H]
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : 0 ≤ (X ^ 2 - Y ^ 2) ^ 2 * (8 * X ^ 2 + Y ^ 2) := by positivity
      have e2 : X ^ 2 * Y ^ 4 * (2 * X ^ 2 + Y ^ 2) ^ 3 - (3 * X ^ 2 * Y ^ 2) ^ 3 =
          X ^ 2 * Y ^ 4 * ((X ^ 2 - Y ^ 2) ^ 2 * (8 * X ^ 2 + Y ^ 2)) := by ring
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ X ^ 2 * Y ^ 4) this]
    have hM6 : X ^ 2 * Y ^ 4 ≤ (travelM X Y ^ 2) ^ 3 := by
      have : (X * Y ^ 2) ^ 2 ≤ (travelM X Y ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      calc X ^ 2 * Y ^ 4 = (X * Y ^ 2) ^ 2 := by ring
        _ ≤ (travelM X Y ^ 3) ^ 2 := this
        _ = (travelM X Y ^ 2) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hH3.trans hM6)
  · have : travelM X Y ^ 2 ≤ ((X + 2 * Y) / 3) ^ 2 := pow_le_pow_left₀ hM.le hu 2
    nlinarith [sq_nonneg (X - Y)]

/-- **Lemma 15.1.1** (a common mean for the travel times): (15.1), (15.2) with `A = Y²`,
`K = X² − Y²`, and (15.4). -/
theorem lemma_15_1_1 :
    (X * Y ^ 2) ^ ((1 : ℝ) / 3) ≤ travelM X Y ∧ travelM X Y ≤ (X + 2 * Y) / 3 ∧
    3 / (2 / Y ^ 2 + 1 / (Y ^ 2 + (X ^ 2 - Y ^ 2))) ≤ travelM X Y ^ 2 ∧
    travelM X Y ^ 2 ≤ Y ^ 2 + (X ^ 2 - Y ^ 2) / 3 ∧
    3 / (X + 2 * Y) ≤ (travelM X Y)⁻¹ ∧ (travelM X Y)⁻¹ ≤ (4 / (X + Y) + 1 / Y) / 3 :=
  ⟨geom_le_travelM hX hY, travelM_le hX hY, (harmonic_le_sq_le hX hY).1,
    (harmonic_le_sq_le hX hY).2, Tminus_le hX hY, le_Tplus hX hY⟩

end

/-- Homogeneity: `M(λX, λY) = λ M(X, Y)`. -/
theorem travelM_smul {l : ℝ} (hl : 0 < l) (X Y : ℝ) : travelM (l * X) (l * Y) = l * travelM X Y := by
  unfold travelM
  have : ∀ t, 1 / sqrt (Vsq (l * X) (l * Y) t) = l⁻¹ * (1 / sqrt (Vsq X Y t)) := by
    intro t
    have e : Vsq (l * X) (l * Y) t = l ^ 2 * Vsq X Y t := by unfold Vsq; ring
    rw [e, sqrt_mul (by positivity), sqrt_sq hl.le]
    field_simp
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, mul_inv, inv_inv]

/-- With unit speed at distance zero, `M(z, 1)` is the mean `M(z)` of Lemma 7.4.2. -/
theorem travelM_one {z : ℝ} (hz : 0 < z) : travelM z 1 = Acute.ODE.Mz z := by
  have h := inv_travelM hz one_pos
  have e : ∀ v, Dv z 1 v = Acute.ODE.Dz z v := fun v => by unfold Dv Acute.ODE.Dz; ring
  simp_rw [e] at h
  rw [Acute.ODE.Mz, Acute.ODE.Iz, ← h, inv_inv]

/-- **(15.5)**, circular identity: `M(cos v, 1) = sin v / v` for `0 < v < π/2`. -/
theorem travelM_cos {v : ℝ} (hv0 : 0 < v) (hv : v < π / 2) : travelM (cos v) 1 = sin v / v := by
  rw [travelM_one (cos_pos_of_mem_Ioo ⟨by linarith, hv⟩)]
  exact Acute.ODE.Mz_cos hv0 (by linarith [pi_pos])

/-- **(15.6)**: `M(cos v, 1) = M(C², C)` with `C = cos(v/2)`. -/
theorem travelM_cos_half {v : ℝ} (hv0 : 0 < v) (hv : v < π / 2) :
    travelM (cos v) 1 = travelM (cos (v / 2) ^ 2) (cos (v / 2)) := by
  have hC : 0 < cos (v / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have := travelM_smul hC (cos (v / 2)) 1
  rw [mul_one, ← sq] at this
  rw [this, travelM_cos hv0 hv, travelM_cos (v := v / 2) (by linarith) (by linarith)]
  have : sin v = 2 * sin (v / 2) * cos (v / 2) := by rw [← sin_two_mul]; ring_nf
  rw [this]
  field_simp

/-- **(15.5)**, logarithmic identity: `M((A + B)/2, √(AB)) = (A − B)/(log A − log B)`. -/
theorem travelM_log {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≠ B) :
    travelM ((A + B) / 2) (sqrt (A * B)) = (A - B) / (log A - log B) := by
  set k := (A - B) / 2 with hk
  set c := sqrt (A * B) with hc
  have hk0 : k ≠ 0 := by rw [hk]; intro h; apply hAB; linarith
  have hc0 : 0 < c := sqrt_pos.2 (mul_pos hA hB)
  have hc2 : c ^ 2 = A * B := sq_sqrt (mul_pos hA hB).le
  have hV : ∀ t, Vsq ((A + B) / 2) c t = c ^ 2 * (1 + (k * t / c) ^ 2) := by
    intro t; unfold Vsq; rw [hc2]; field_simp; rw [hc2]; ring
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => arsinh (k * t / c) / k)
      (1 / sqrt (Vsq ((A + B) / 2) c t)) t := by
    intro t _
    have := (((hasDerivAt_id t).const_mul k).div_const c).arsinh.div_const k
    refine this.congr_deriv ?_
    rw [hV, sqrt_mul (by positivity), sqrt_sq hc0.le]
    simp only [id, smul_eq_mul, mul_one]
    have : 0 < sqrt (1 + (k * t / c) ^ 2) := sqrt_pos.2 (by positivity)
    field_simp
  have hcont : ContinuousOn (fun t => 1 / sqrt (Vsq ((A + B) / 2) c t)) (uIcc 0 1) := by
    apply ContinuousOn.div continuousOn_const (by unfold Vsq; fun_prop)
    intro t _; rw [hV]; exact (sqrt_pos.2 (by positivity)).ne'
  have hI := integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)
  simp only [mul_one, mul_zero, zero_div, arsinh_zero, sub_zero] at hI
  have harsinh : arsinh (k / c) = (log A - log B) / 2 := by
    unfold arsinh
    have e1 : 1 + (k / c) ^ 2 = ((A + B) / (2 * c)) ^ 2 := by
      field_simp; rw [hc2, hk]; ring
    rw [e1, sqrt_sq (by positivity)]
    have e2 : k / c + (A + B) / (2 * c) = A / c := by rw [hk]; field_simp; ring
    rw [e2, log_div hA.ne' hc0.ne', hc, log_sqrt (mul_pos hA hB).le, log_mul hA.ne' hB.ne']
    ring
  rw [travelM, hI, harsinh, hk]
  have : log A - log B ≠ 0 := by
    intro h
    apply hAB
    exact log_injOn_pos hA hB (by linarith)
  field_simp

/-- The hyperbolic analogue of (15.5): `M(cosh v, 1) = sinh v / v` for `v ≠ 0`, from the
logarithmic identity with `A = e^v`, `B = e^{-v}`. -/
theorem travelM_cosh {v : ℝ} (hv : v ≠ 0) : travelM (cosh v) 1 = sinh v / v := by
  have h := travelM_log (exp_pos v) (exp_pos (-v)) (by
    intro h; apply hv; have := exp_injective h; linarith)
  rw [← exp_add, add_neg_cancel, exp_zero, sqrt_one, log_exp, log_exp,
    ← cosh_eq] at h
  rw [h, sinh_eq]
  field_simp
  ring

/-! ## Circular and hyperbolic arcs: (15.3) -/

/-- The coefficients `(A, K)` of (15.3) for a circular arc. -/
def circA (μ v : ℝ) : ℝ := 1 / (4 * μ ^ 2) * (2 / (1 - cos v))
def circK (μ : ℝ) : ℝ := 1 / (4 * μ ^ 2) * (-1)
/-- The coefficients `(A, K)` of (15.3) for a hyperbolic arc. -/
def hypA (μ v : ℝ) : ℝ := 1 / (4 * μ ^ 2) * (2 / (cosh v - 1))
def hypK (μ : ℝ) : ℝ := 1 / (4 * μ ^ 2) * 1

/-- The harmonic mean `H(A, K) = 3/(2/A + 1/(A + K))` of (15.2). -/
def Hmean (A K : ℝ) : ℝ := 3 / (2 / A + 1 / (A + K))


/-- (15.2) in the coefficients `(A, K)`: if the squared speeds are `A + K t²` with `A > 0`,
`A + K > 0`, then `H(A, K) ≤ M² ≤ A + K/3`. -/
theorem Hmean_le_sq_le {A K : ℝ} (hA : 0 < A) (hAK : 0 < A + K) :
    Hmean A K ≤ travelM (sqrt (A + K)) (sqrt A) ^ 2 ∧
      travelM (sqrt (A + K)) (sqrt A) ^ 2 ≤ A + K / 3 := by
  have h := harmonic_le_sq_le (sqrt_pos.2 hAK) (sqrt_pos.2 hA)
  rw [sq_sqrt hAK.le, sq_sqrt hA.le] at h
  unfold Hmean
  constructor
  · convert h.1 using 3; ring
  · convert h.2 using 2; ring

lemma one_sub_cos_eq (v : ℝ) : 1 - cos v = 2 * sin (v / 2) ^ 2 := by
  have h := cos_two_mul (v / 2)
  rw [show 2 * (v / 2) = v by ring] at h
  have := sin_sq_add_cos_sq (v / 2)
  linarith

lemma cosh_sub_one_eq (v : ℝ) : cosh v - 1 = 2 * sinh (v / 2) ^ 2 := by
  have h := cosh_two_mul (v / 2)
  rw [show 2 * (v / 2) = v by ring] at h
  have := cosh_sq_sub_sinh_sq (v / 2)
  rw [h]; nlinarith

/-- **(15.3)**, circular arc: the normalized chord `ξ(x) = sin(x/(2μ))/sin(v/2)` has squared
speed `A + K ξ²` with `(A, K) = (1/(4μ²))(2/(1 − cos v), −1)`; its travel time from `ξ = 0`
to `ξ = 1` is `μv`, so (15.2) bounds `1/(μv)²`. -/
theorem arc_circ {μ v : ℝ} (hμ : 0 < μ) (hv0 : 0 < v) (hv : v < π) :
    (∀ x, HasDerivAt (fun x => sin (x / (2 * μ)) / sin (v / 2))
        (cos (x / (2 * μ)) / (2 * μ * sin (v / 2))) x ∧
      (cos (x / (2 * μ)) / (2 * μ * sin (v / 2))) ^ 2 =
        circA μ v + circK μ * (sin (x / (2 * μ)) / sin (v / 2)) ^ 2) ∧
    travelM (sqrt (circA μ v + circK μ)) (sqrt (circA μ v)) = 1 / (μ * v) ∧
    Hmean (circA μ v) (circK μ) ≤ 1 / (μ * v) ^ 2 ∧
    1 / (μ * v) ^ 2 ≤ circA μ v + circK μ / 3 := by
  set s := sin (v / 2) with hs
  have hs0 : 0 < s := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : s < 1 := by
    rw [hs]
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := v / 2) (y := π / 2) (by linarith)
      (le_refl _) (by linarith)
    rwa [sin_pi_div_two] at this
  have hA : circA μ v = 1 / (4 * μ ^ 2 * s ^ 2) := by
    unfold circA; rw [one_sub_cos_eq, ← hs]; field_simp
  have hK : circK μ = -1 / (4 * μ ^ 2) := by unfold circK; ring
  have hApos : 0 < circA μ v := by rw [hA]; positivity
  have hAK : 0 < circA μ v + circK μ := by
    rw [hA, hK]
    have : 0 < 1 - s ^ 2 := by nlinarith
    have e : 1 / (4 * μ ^ 2 * s ^ 2) + -1 / (4 * μ ^ 2) = (1 - s ^ 2) / (4 * μ ^ 2 * s ^ 2) := by
      field_simp; ring
    rw [e]; positivity
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - s ^ 2 * t ^ 2 := by
    intro t ht
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have : s ^ 2 * t ^ 2 ≤ s ^ 2 := by nlinarith
    nlinarith
  have hM : travelM (sqrt (circA μ v + circK μ)) (sqrt (circA μ v)) = 1 / (μ * v) := by
    have hV : ∀ t, Vsq (sqrt (circA μ v + circK μ)) (sqrt (circA μ v)) t =
        (1 - s ^ 2 * t ^ 2) / (4 * μ ^ 2 * s ^ 2) := by
      intro t
      unfold Vsq
      rw [sq_sqrt hAK.le, sq_sqrt hApos.le, hA, hK]
      field_simp; ring
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => 2 * μ * arcsin (s * t))
        (1 / sqrt (Vsq (sqrt (circA μ v + circK μ)) (sqrt (circA μ v)) t)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hst : s * t < 1 := by nlinarith [ht.1, ht.2]
      have hst0 : 0 ≤ s * t := mul_nonneg hs0.le ht.1
      have := ((hasDerivAt_arcsin (by linarith) hst.ne).comp t
        ((hasDerivAt_id t).const_mul s)).const_mul (2 * μ)
      refine this.congr_deriv ?_
      rw [hV, sqrt_div (hpos t ht).le, show 4 * μ ^ 2 * s ^ 2 = (2 * μ * s) ^ 2 by ring,
        sqrt_sq (by positivity)]
      have : 0 < sqrt (1 - s ^ 2 * t ^ 2) := sqrt_pos.2 (hpos t ht)
      simp only [mul_one]
      rw [mul_pow]
      field_simp
    have hcont : ContinuousOn (fun t => 1 / sqrt (Vsq (sqrt (circA μ v + circK μ))
        (sqrt (circA μ v)) t)) (uIcc 0 1) := by
      apply ContinuousOn.div continuousOn_const (by unfold Vsq; fun_prop)
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [hV]
      exact (sqrt_pos.2 (div_pos (hpos t ht) (by positivity))).ne'
    have hI := integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [mul_one, mul_zero, arcsin_zero, mul_zero, sub_zero, hs,
      arcsin_sin (by linarith [pi_pos]) (by linarith)] at hI
    rw [travelM, hI]
    field_simp
  refine ⟨fun x => ⟨?_, ?_⟩, hM, ?_⟩
  · have := ((hasDerivAt_sin (x / (2 * μ))).comp x ((hasDerivAt_id x).div_const (2 * μ))).div_const s
    refine this.congr_deriv ?_
    field_simp
  · rw [hA, hK]
    have := sin_sq_add_cos_sq (x / (2 * μ))
    field_simp
    linear_combination (4 : ℝ) * this
  · have h := Hmean_le_sq_le hApos hAK
    rw [hM] at h
    rw [div_pow, one_pow] at h
    exact h

/-- **(15.3)**, hyperbolic arc: `ξ(x) = sinh(x/(2μ))/sinh(v/2)` has squared speed `A + K ξ²` with
`(A, K) = (1/(4μ²))(2/(cosh v − 1), 1)`; its travel time is `μv`. -/
theorem arc_hyp {μ v : ℝ} (hμ : 0 < μ) (hv0 : 0 < v) :
    (∀ x, HasDerivAt (fun x => sinh (x / (2 * μ)) / sinh (v / 2))
        (cosh (x / (2 * μ)) / (2 * μ * sinh (v / 2))) x ∧
      (cosh (x / (2 * μ)) / (2 * μ * sinh (v / 2))) ^ 2 =
        hypA μ v + hypK μ * (sinh (x / (2 * μ)) / sinh (v / 2)) ^ 2) ∧
    travelM (sqrt (hypA μ v + hypK μ)) (sqrt (hypA μ v)) = 1 / (μ * v) ∧
    Hmean (hypA μ v) (hypK μ) ≤ 1 / (μ * v) ^ 2 ∧
    1 / (μ * v) ^ 2 ≤ hypA μ v + hypK μ / 3 := by
  set s := sinh (v / 2) with hs
  have hs0 : 0 < s := sinh_pos_iff.2 (by linarith)
  have hA : hypA μ v = 1 / (4 * μ ^ 2 * s ^ 2) := by
    unfold hypA; rw [cosh_sub_one_eq, ← hs]; field_simp
  have hK : hypK μ = 1 / (4 * μ ^ 2) := by unfold hypK; ring
  have hApos : 0 < hypA μ v := by rw [hA]; positivity
  have hAK : 0 < hypA μ v + hypK μ := by rw [hK]; positivity
  have hM : travelM (sqrt (hypA μ v + hypK μ)) (sqrt (hypA μ v)) = 1 / (μ * v) := by
    have hV : ∀ t, Vsq (sqrt (hypA μ v + hypK μ)) (sqrt (hypA μ v)) t =
        (1 + s ^ 2 * t ^ 2) / (4 * μ ^ 2 * s ^ 2) := by
      intro t
      unfold Vsq
      rw [sq_sqrt hAK.le, sq_sqrt hApos.le, hA, hK]
      field_simp; ring
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => 2 * μ * arsinh (s * t))
        (1 / sqrt (Vsq (sqrt (hypA μ v + hypK μ)) (sqrt (hypA μ v)) t)) t := by
      intro t _
      have := (((hasDerivAt_id t).const_mul s).arsinh).const_mul (2 * μ)
      refine this.congr_deriv ?_
      rw [hV, sqrt_div (by positivity), show 4 * μ ^ 2 * s ^ 2 = (2 * μ * s) ^ 2 by ring,
        sqrt_sq (by positivity)]
      have : 0 < sqrt (1 + s ^ 2 * t ^ 2) := sqrt_pos.2 (by positivity)
      simp only [id, mul_one, smul_eq_mul]
      rw [mul_pow]
      field_simp
    have hcont : ContinuousOn (fun t => 1 / sqrt (Vsq (sqrt (hypA μ v + hypK μ))
        (sqrt (hypA μ v)) t)) (uIcc 0 1) := by
      apply ContinuousOn.div continuousOn_const (by unfold Vsq; fun_prop)
      intro t _
      rw [hV]
      exact (sqrt_pos.2 (by positivity)).ne'
    have hI := integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [mul_one, mul_zero, arsinh_zero, mul_zero, sub_zero, hs, arsinh_sinh] at hI
    rw [travelM, hI]
    field_simp
  refine ⟨fun x => ⟨?_, ?_⟩, hM, ?_⟩
  · have := ((hasDerivAt_sinh (x / (2 * μ))).comp x ((hasDerivAt_id x).div_const (2 * μ))).div_const s
    refine this.congr_deriv ?_
    field_simp
  · rw [hA, hK]
    have := cosh_sq_sub_sinh_sq (x / (2 * μ))
    field_simp
    linear_combination (4 : ℝ) * this
  · have h := Hmean_le_sq_le hApos hAK
    rw [hM] at h
    rw [div_pow, one_pow] at h
    exact h


/-! ## Corollary 15.1.2 -/

/-- The lower comparison function `R₁(z) = (14 + z)/(3(3 + 2z))` of (15.7). -/
def R1 (z : ℝ) : ℝ := (14 + z) / (3 * (3 + 2 * z))

/-- The upper comparison function `R₀(z) = (19 + 11z)/(3(1 + z)(4 + z))` of (15.7). -/
def R0 (z : ℝ) : ℝ := (19 + 11 * z) / (3 * (1 + z) * (4 + z))

lemma alg0 {D₀ Dξ w q : ℝ} (hD : D₀ + w * q ≠ 0) (hD₀ : D₀ ≠ 0) (hDξ : Dξ ≠ 0) :
    1 / (D₀ + w * q) - (1 / D₀ + (-w / D₀) * (2 / Dξ - D₀ / Dξ ^ 2) * q +
      (-((-w / D₀) * w / Dξ ^ 2)) * q ^ 2) =
    (-w / D₀) * (q * (D₀ + w * q - Dξ) ^ 2 / ((D₀ + w * q) * Dξ ^ 2)) := by
  field_simp
  ring

lemma alg1 {D₀ Dη w q : ℝ} (hD : D₀ + w * q ≠ 0) (hDη : Dη ≠ 0) (h1 : D₀ + w = 1) :
    1 / (D₀ + w * q) - ((1 - (-w) * (2 / Dη - D₀ / Dη ^ 2)) +
      ((-w) * (2 / Dη - D₀ / Dη ^ 2) + (-w) * w / Dη ^ 2) * q + (-((-w) * w / Dη ^ 2)) * q ^ 2) =
    -(-w) * ((1 - q) * (D₀ + w * q - Dη) ^ 2 / ((D₀ + w * q) * Dη ^ 2)) := by
  have : D₀ = 1 - w := by linarith
  subst this
  field_simp
  ring

open Acute.ODE in
/-- The Jensen bounds for the endpoint `i = 0` (weight `v²`, mean `ξ₀ = 3/5`) and `i = 1`
(weight `1 − v²`, mean `ξ₁ = 1/5`), with the sign of `z − 1`. -/
lemma Iz_R0_R1 {z : ℝ} (hz : 0 ≤ z) :
    ((z ≤ 1 → R1 z ≤ Iz z ∧ Iz z ≤ R0 z) ∧ (1 ≤ z → R0 z ≤ Iz z ∧ Iz z ≤ R1 z)) := by
  set D₀ := (1 + z) / 2 with hD₀
  set c₀ := (z - 1) / (2 * D₀) with hc₀
  set Dξ := (4 + z) / 5 with hDξ
  set c₁ := (z - 1) / 2 with hc₁
  set Dη := (3 + 2 * z) / 5 with hDη
  have hD₀p : 0 < D₀ := by positivity
  have hDξp : 0 < Dξ := by positivity
  have hDηp : 0 < Dη := by positivity
  have hz' : -1 / 2 ≤ z := by linarith
  -- the two trial polynomials
  set P₀ : ℝ → ℝ := fun v => (1 / D₀) + (c₀ * (2 / Dξ - D₀ / Dξ ^ 2)) * v ^ 2 +
    (-(c₀ * ((1 - z) / 2) / Dξ ^ 2)) * v ^ 4 with hP₀
  set P₁ : ℝ → ℝ := fun v => (1 - c₁ * (2 / Dη - ((1 + z) / 2) / Dη ^ 2)) +
    (c₁ * (2 / Dη - ((1 + z) / 2) / Dη ^ 2) + c₁ * ((1 - z) / 2) / Dη ^ 2) * v ^ 2 +
    (-(c₁ * ((1 - z) / 2) / Dη ^ 2)) * v ^ 4 with hP₁
  have e₀ : ∀ v ∈ Icc (0 : ℝ) 1, 1 / Dz z v - P₀ v =
      c₀ * (v ^ 2 * (Dz z v - Dξ) ^ 2 / (Dz z v * Dξ ^ 2)) := by
    intro v hv
    have hD := Dz_pos hz' hv
    have hDe : Dz z v = D₀ + (1 - z) / 2 * v ^ 2 := by unfold Dz; simp only [hD₀]; ring
    rw [hDe] at hD ⊢
    have hc : c₀ = -((1 - z) / 2) / D₀ := by simp only [hc₀]; field_simp; ring
    have := alg0 (q := v ^ 2) hD.ne' hD₀p.ne' hDξp.ne'
    simp only [hP₀]
    rw [hc]
    convert this using 2; ring
  have e₁ : ∀ v ∈ Icc (0 : ℝ) 1, 1 / Dz z v - P₁ v =
      -c₁ * ((1 - v ^ 2) * (Dz z v - Dη) ^ 2 / (Dz z v * Dη ^ 2)) := by
    intro v hv
    have hD := Dz_pos hz' hv
    have hDe : Dz z v = (1 + z) / 2 + (1 - z) / 2 * v ^ 2 := by unfold Dz; ring
    rw [hDe] at hD ⊢
    have hc : c₁ = -((1 - z) / 2) := by simp only [hc₁]; ring
    have := alg1 (q := v ^ 2) hD.ne' hDηp.ne' (by ring)
    simp only [hP₁]
    rw [hc]
    convert this using 2; ring
  have hq₀ : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ v ^ 2 * (Dz z v - Dξ) ^ 2 / (Dz z v * Dξ ^ 2) := by
    intro v hv; have := Dz_pos hz' hv; positivity
  have hq₁ : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - v ^ 2) * (Dz z v - Dη) ^ 2 / (Dz z v * Dη ^ 2) := by
    intro v hv
    have := Dz_pos hz' hv
    have : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    positivity
  have iP₀ : ∫ v in (0 : ℝ)..1, P₀ v = R0 z := by
    simp only [hP₀]
    rw [integral_quartic]
    simp only [hc₀, hD₀, hDξ, R0]
    field_simp
    ring
  have iP₁ : ∫ v in (0 : ℝ)..1, P₁ v = R1 z := by
    simp only [hP₁]
    rw [integral_quartic]
    simp only [hc₁, hDη, R1]
    field_simp
    ring
  have hP₀i : IntervalIntegrable P₀ MeasureTheory.volume 0 1 := by
    simp only [hP₀]; apply Continuous.intervalIntegrable; fun_prop
  have hP₁i : IntervalIntegrable P₁ MeasureTheory.volume 0 1 := by
    simp only [hP₁]; apply Continuous.intervalIntegrable; fun_prop
  have hDi := inv_Dz_intervalIntegrable hz'
  refine ⟨fun h1 => ⟨?_, ?_⟩, fun h1 => ⟨?_, ?_⟩⟩
  · rw [← iP₁]
    refine integral_mono_on zero_le_one hP₁i hDi fun v hv => ?_
    have := e₁ v hv
    have : 0 ≤ -c₁ := by simp only [hc₁]; linarith
    nlinarith [mul_nonneg this (hq₁ v hv)]
  · rw [← iP₀]
    refine integral_mono_on zero_le_one hDi hP₀i fun v hv => ?_
    have := e₀ v hv
    have : c₀ ≤ 0 := by simp only [hc₀]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this (hq₀ v hv)]
  · rw [← iP₀]
    refine integral_mono_on zero_le_one hP₀i hDi fun v hv => ?_
    have := e₀ v hv
    have : 0 ≤ c₀ := by simp only [hc₀]; apply div_nonneg <;> linarith
    nlinarith [mul_nonneg this (hq₀ v hv)]
  · rw [← iP₁]
    refine integral_mono_on zero_le_one hDi hP₁i fun v hv => ?_
    have := e₁ v hv
    have : -c₁ ≤ 0 := by simp only [hc₁]; linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this (hq₁ v hv)]

/-- **Corollary 15.1.2** (travel time relative to each endpoint), `0 < z ≤ 1`:
`R₁(z) ≤ R(z) ≤ R₀(z)` with `R(z) = 1/M(z, 1)`. -/
theorem cor_15_1_2 {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    R1 z ≤ (travelM z 1)⁻¹ ∧ (travelM z 1)⁻¹ ≤ R0 z := by
  rw [travelM_one hz0, Acute.ODE.Mz, inv_inv]
  exact (Iz_R0_R1 hz0.le).1 hz1

/-- **Corollary 15.1.2**, reversed for `z ≥ 1`. -/
theorem cor_15_1_2_rev {z : ℝ} (hz : 1 ≤ z) :
    R0 z ≤ (travelM z 1)⁻¹ ∧ (travelM z 1)⁻¹ ≤ R1 z := by
  rw [travelM_one (by linarith), Acute.ODE.Mz, inv_inv]
  exact (Iz_R0_R1 (by linarith)).2 hz

/-- **(15.8)**, circular: `sin u · R₁(cos u) ≤ u` for `0 ≤ u ≤ π/2`. -/
theorem sin_mul_R1_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 2) : sin u * R1 (cos u) ≤ u := by
  rcases eq_or_lt_of_le hu0 with h | h
  · subst h; simp
  have hs : 0 < sin u := sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])
  have hc : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith, hu⟩
  have hI : Acute.ODE.Iz (cos u) = u / sin u := by
    have := Acute.ODE.Mz_cos h (by linarith [pi_pos])
    rw [Acute.ODE.Mz] at this
    rw [← inv_inv (Acute.ODE.Iz (cos u)), this, inv_div]
  have := ((Iz_R0_R1 hc).1 (cos_le_one u)).1
  rw [hI, le_div_iff₀ hs] at this
  linarith

/-- **(15.8)**, hyperbolic: `v ≤ sinh v · R₁(cosh v)` for `v ≥ 0`. -/
theorem le_sinh_mul_R1 {v : ℝ} (hv0 : 0 ≤ v) : v ≤ sinh v * R1 (cosh v) := by
  rcases eq_or_lt_of_le hv0 with h | h
  · subst h; simp
  have hs : 0 < sinh v := sinh_pos_iff.2 h
  have := (cor_15_1_2_rev (one_le_cosh v)).2
  rw [travelM_cosh h.ne', inv_div, div_le_iff₀ hs] at this
  linarith


/-! ## Lemma 15.1.3 -/

/-- The hyperbolic time from the chord bound `T₊` of (15.4):
`3v ≤ 3 sinh v · T₊(cosh v, 1) = sinh v + 4 tanh(v/2)` for `v > 0`. -/
theorem three_mul_le_sinh {v : ℝ} (hv : 0 < v) :
    3 * v ≤ sinh v + 4 * (sinh v / (cosh v + 1)) := by
  have hs : 0 < sinh v := sinh_pos_iff.2 hv
  have hc : 0 < cosh v := cosh_pos v
  have h := le_Tplus hc one_pos
  rw [travelM_cosh hv.ne', inv_div, div_le_iff₀ hs] at h
  have e : (4 / (cosh v + 1) + 1 / 1) / 3 * sinh v = (sinh v + 4 * (sinh v / (cosh v + 1))) / 3 := by
    field_simp; ring
  linarith

/-- `sinh v / (cosh v + 1) = tanh(v/2)`, the half-angle form used in Lemma 15.1.3. -/
lemma sinh_div_cosh_add_one (v : ℝ) : sinh v / (cosh v + 1) = tanh (v / 2) := by
  have h1 : sinh v = 2 * sinh (v / 2) * cosh (v / 2) := by
    rw [← sinh_two_mul]; ring_nf
  have h2 : cosh v + 1 = 2 * cosh (v / 2) ^ 2 := by
    have := cosh_two_mul (v / 2)
    rw [show 2 * (v / 2) = v by ring] at this
    have := cosh_sq_sub_sinh_sq (v / 2)
    nlinarith
  have hc := cosh_pos (v / 2)
  rw [h1, h2, tanh_eq_sinh_div_cosh]
  field_simp

/-- `q = (√3 − 1)/2`, so that `2q(1 + q) = 1`. -/
def qL : ℝ := (sqrt 3 - 1) / 2
/-- `α = arccos q`. -/
def αL : ℝ := arccos qL
/-- `b = sin α`. -/
def bL : ℝ := sin αL
/-- `A = 1 + 2q − q²`. -/
def AL : ℝ := 1 + 2 * qL - qL ^ 2

lemma sqrt3_sq : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)

lemma qL_rel : 2 * qL * (1 + qL) = 1 := by
  unfold qL; nlinarith [sqrt3_sq]

lemma qL_sq : qL ^ 2 = 1 / 2 - qL := by nlinarith [qL_rel]

lemma qL_bounds : 0.366 < qL ∧ qL < 0.3661 := by
  have h1 : (1.732 : ℝ) < sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : sqrt 3 < 1.7322 := by rw [sqrt_lt' (by norm_num)]; norm_num
  unfold qL; constructor <;> linarith

lemma cos_αL : cos αL = qL := by
  obtain ⟨h1, h2⟩ := qL_bounds
  exact cos_arccos (by linarith) (by linarith)

lemma bL_sq : bL ^ 2 = 1 - qL ^ 2 := by
  unfold bL; rw [← cos_αL]; linarith [sin_sq_add_cos_sq αL]

lemma bL_pos : 0 < bL := by
  obtain ⟨h1, h2⟩ := qL_bounds
  unfold bL αL
  rw [sin_arccos]
  apply sqrt_pos.2; nlinarith

lemma αL_mem : 0 ≤ αL ∧ αL ≤ π / 2 := by
  obtain ⟨h1, h2⟩ := qL_bounds
  exact ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (by linarith)⟩

/-- The common quadratic relation of Lemma 15.1.3: `cos(2α) = −2q` and `1 + b² = (1 + q)²`. -/
theorem lemma_15_1_3_setup : 2 * qL * (1 + qL) = 1 ∧ cos (2 * αL) = -2 * qL ∧
    1 + bL ^ 2 = (1 + qL) ^ 2 := by
  refine ⟨qL_rel, ?_, ?_⟩
  · rw [cos_two_mul, cos_αL, qL_sq]; ring
  · rw [bL_sq]; nlinarith [qL_rel]

/-- **Lemma 15.1.3** (arc comparisons at the half-angle), first inequality:
`2b arsinh b < π/2`. -/
theorem lemma_15_1_3_a : 2 * bL * arsinh bL < π / 2 := by
  obtain ⟨hq1, hq2⟩ := qL_bounds
  have hb := bL_pos
  have hv : 0 < arsinh bL := arsinh_pos_iff.2 hb
  have h := three_mul_le_sinh hv
  rw [sinh_arsinh, cosh_arsinh, show 1 + bL ^ 2 = (1 + qL) ^ 2 from lemma_15_1_3_setup.2.2,
    sqrt_sq (by linarith)] at h
  -- the circular lower bound at `u = π/2`: `R₁(0) = 14/9 ≤ π/2`
  have hπ := sin_mul_R1_le (u := π / 2) (by positivity) le_rfl
  rw [sin_pi_div_two, cos_pi_div_two, one_mul] at hπ
  have hR : R1 0 = 14 / 9 := by unfold R1; norm_num
  rw [hR] at hπ
  have hb2 : bL ^ 2 = 1 / 2 + qL := by rw [bL_sq, qL_sq]; ring
  -- `2b arsinh b ≤ (2b²/3)(6 + q)/(2 + q) < 14/9`
  have h2 : 2 * bL * arsinh bL ≤ 2 * bL * ((bL + 4 * (bL / (1 + qL + 1))) / 3) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have h3 : 2 * bL * ((bL + 4 * (bL / (1 + qL + 1))) / 3) < 14 / 9 := by
    have e : 2 * bL * ((bL + 4 * (bL / (1 + qL + 1))) / 3) =
        2 * bL ^ 2 * (6 + qL) / (3 * (2 + qL)) := by field_simp; ring
    rw [e, hb2, div_lt_iff₀ (by positivity)]
    nlinarith [qL_sq]
  linarith

/-- **Lemma 15.1.3** (arc comparisons at the half-angle), second inequality:
`log A / q < α / b`. -/
theorem lemma_15_1_3_b : log AL / qL < αL / bL := by
  obtain ⟨hq1, hq2⟩ := qL_bounds
  have hb := bL_pos
  have hA : AL = 1 / 2 + 3 * qL := by unfold AL; rw [qL_sq]; ring
  have hA1 : 1 < AL := by rw [hA]; linarith
  have hA0 : 0 < AL := by linarith
  have hv : 0 < log AL := log_pos hA1
  have h := three_mul_le_sinh hv
  have hsh : sinh (log AL) = (AL ^ 2 - 1) / (2 * AL) := by
    rw [sinh_eq, exp_log hA0, exp_neg, exp_log hA0]; field_simp
  have hch : cosh (log AL) = (AL ^ 2 + 1) / (2 * AL) := by
    rw [cosh_eq, exp_log hA0, exp_neg, exp_log hA0]; field_simp
  rw [hsh, hch] at h
  -- the circular lower bound at `u = α`: `R₁(q) ≤ α/b`
  have hc := sin_mul_R1_le αL_mem.1 αL_mem.2
  rw [cos_αL, ← bL] at hc
  have hR : R1 qL ≤ αL / bL := by rw [le_div_iff₀ hb]; linarith
  have hS : (AL ^ 2 - 1) / (2 * AL) + 4 * ((AL ^ 2 - 1) / (2 * AL) / ((AL ^ 2 + 1) / (2 * AL) + 1)) =
      (AL ^ 2 - 1) / (2 * AL) + 4 * ((AL - 1) / (AL + 1)) := by
    congr 2; field_simp; ring
  rw [hS] at h
  have hkey : ((AL ^ 2 - 1) / (2 * AL) + 4 * ((AL - 1) / (AL + 1))) / (3 * qL) < R1 qL := by
    unfold R1
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hA]
    have e : ((1 / 2 + 3 * qL) ^ 2 - 1) / (2 * (1 / 2 + 3 * qL)) +
        4 * ((1 / 2 + 3 * qL - 1) / (1 / 2 + 3 * qL + 1)) =
        ((1 / 2 + 3 * qL) ^ 2 - 1) * (1 / 2 + 3 * qL + 1) / (2 * (1 / 2 + 3 * qL) * (1 / 2 + 3 * qL + 1)) +
        4 * (1 / 2 + 3 * qL - 1) * (2 * (1 / 2 + 3 * qL)) /
          (2 * (1 / 2 + 3 * qL) * (1 / 2 + 3 * qL + 1)) := by
      field_simp
    rw [e, ← add_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h2 := qL_sq
    have h3 : qL ^ 3 = qL / 2 - qL ^ 2 := by linear_combination qL * h2
    have h4 : qL ^ 4 = qL ^ 2 / 2 - qL ^ 3 := by linear_combination qL ^ 2 * h2
    have h5 : qL ^ 5 = qL ^ 3 / 2 - qL ^ 4 := by linear_combination qL ^ 3 * h2
    nlinarith
  have hlog : log AL / qL ≤ ((AL ^ 2 - 1) / (2 * AL) + 4 * ((AL - 1) / (AL + 1))) / (3 * qL) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  linarith

end Travel

end AngledSofa
