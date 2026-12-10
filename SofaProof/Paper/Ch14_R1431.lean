import SofaProof.Teardrop.AreaVolume
import SofaProof.Monotonicity.Teardrop

/-!
# Remark 14.3.1: the shape of the teardrop at the right angle

Remark 14.3.1 (Shape) states: at `θ = π/2` we have `m = 0`. The arcs `A` and `C` form a
half-disc of radius `1/2` and `q` is a circular arc of radius `1/√2`. So `T_{π/2}` is a
half-disc, a `1/2 × 1` rectangle and a circular segment, of area
`π/8 + 1/2 + (π/8 − 1/4)`. The radii are exactly sinusoidal in `t` with frequency
`ν = √(4 − cos²θ)/sin θ`.

We prove, with the definitions of the specification (`Teardrop.m`, `Teardrop.ρA`, `Teardrop.A`,
`Teardrop.C`, `Teardrop.q`, `teardrop`, `Tarea`):

* `m_half`, `rhoA_half`, `rhoC_half`: `m(π/2) = 0` and `ϱ_A = ϱ_C = 1/2`;
* `A_half`, `C_half`, `q_half`: the explicit curves, `A(t) = ((cos t − 1)/2, sin t/2)`,
  `C(t) = ((sin t − 1)/2, −cos t/2)`, `q(t) = (−1/2 − (cos t + sin t)/2, (cos t − sin t)/2)`;
* `A_circle`, `C_circle`, `q_circle`: `A` and `C` lie on the circle of radius `1/2` about
  `(−1/2, 0)` (together they run over its right half, from `(−1/2, −1/2)` through `(0, 0)` to
  `(−1/2, 1/2)`), and `q` lies on the circle of radius `1/√2` about the same center;
* `slice_half`: for `|y| < 1/2` the slice of `T_{π/2}` at height `y` is
  `[−1/2 − √(1/2 − y²), −1/2 + √(1/4 − y²)]`;
* `mem_teardrop_half_iff`: for `|y| < 1/2`, `(x, y) ∈ T_{π/2}` iff `(x, y)` lies in the
  half-disc `{x ≥ −1/2, (x + 1/2)² + y² ≤ 1/4}`, the rectangle `[−1, −1/2] × [−1/2, 1/2]`, or the
  circular segment `{x ≤ −1, (x + 1/2)² + y² ≤ 1/2}`. (The teardrop lies in the strip
  `|y| ≤ 1/2`, `Teardrop.Angle.mem_strip`, and the two boundary lines of the strip are null.)
* `area_half`: `|T_{π/2}| = π/8 + 1/2 + (π/8 − 1/4)`;
* `rhoA_sinusoidal`: `ϱ_A(t) = 1/(2 + c) + m (cos ν(t − γ/2) + χ sin ν(t − γ/2))` with
  `ν = √(4 − cos²θ)/sin θ` (this is the definition of `ϱ_A`).

The remark's description of the limit `θ → π` (a long, thin, pointed body of length `≍ 1/γ`
with tip angle `2γ`) is formalized in precise form in `Ch14_R1431B.lean`
(`AngledSofa.Paper.R1431B.remark1431_limit`).
-/

noncomputable section

namespace AngledSofa.Paper.R1431

open Real Set MeasureTheory intervalIntegral

/-- `m(π/2) = 0`. -/
theorem m_half : Teardrop.m (π / 2) = 0 := by simp [Teardrop.m, cos_pi_div_two]

/-- `ϱ_A = 1/2` at `θ = π/2`. -/
theorem rhoA_half (t : ℝ) : Teardrop.ρA (π / 2) t = 1 / 2 := by
  rw [Teardrop.ρA, m_half, cos_pi_div_two]; ring

/-- `ϱ_C = 1/2` at `θ = π/2`. -/
theorem rhoC_half (t : ℝ) : Teardrop.ρC (π / 2) t = 1 / 2 := rhoA_half _

/-- **The radii are sinusoidal** with frequency `ν = √(4 − cos²θ)/sin θ` (definition of `ϱ_A`). -/
theorem rhoA_sinusoidal (θ t : ℝ) :
    Teardrop.ρA θ t = 1 / (2 + cos θ) + Teardrop.m θ *
      (cos (√(4 - cos θ ^ 2) / sin θ * (t - (π - θ) / 2)) +
        Teardrop.χ θ * sin (√(4 - cos θ ^ 2) / sin θ * (t - (π - θ) / 2))) := rfl

theorem Ax_half (t : ℝ) : Teardrop.Ax (π / 2) t = (cos t - 1) / 2 := by
  have e : ∀ x, Teardrop.ρA (π / 2) x * cos (π / 2 + x) = -(1 / 2) * sin x := fun x => by
    rw [rhoA_half, add_comm, cos_add_pi_div_two]; ring
  rw [Teardrop.Ax, integral_congr fun x _ => e x, intervalIntegral.integral_const_mul,
    integral_sin, cos_zero]
  ring

theorem Ay_half (t : ℝ) : Teardrop.Ay (π / 2) t = sin t / 2 := by
  have e : ∀ x, Teardrop.ρA (π / 2) x * sin (π / 2 + x) = (1 / 2) * cos x := fun x => by
    rw [rhoA_half, add_comm, sin_add_pi_div_two]
  rw [Teardrop.Ay, integral_congr fun x _ => e x, intervalIntegral.integral_const_mul,
    integral_cos, sin_zero]
  ring

theorem Cx_half (t : ℝ) : Teardrop.Cx (π / 2) t = (sin t - 1) / 2 := by
  have e : ∀ x, Teardrop.ρC (π / 2) x * cos x = (1 / 2) * cos x := fun x => by
    rw [rhoC_half]
  rw [Teardrop.Cx, show π - π / 2 = π / 2 by ring, integral_congr fun x _ => e x,
    intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two]
  ring

theorem Cy_half (t : ℝ) : Teardrop.Cy (π / 2) t = -cos t / 2 := by
  have e : ∀ x, Teardrop.ρC (π / 2) x * sin x = (1 / 2) * sin x := fun x => by
    rw [rhoC_half]
  rw [Teardrop.Cy, show π - π / 2 = π / 2 by ring, integral_congr fun x _ => e x,
    intervalIntegral.integral_const_mul, integral_sin, cos_pi_div_two]
  ring

theorem qx_half (t : ℝ) : Teardrop.qx (π / 2) t = -1 / 2 - (cos t + sin t) / 2 := by
  rw [Teardrop.qx, Teardrop.q0x, Ax_half, Cx_half, Cx_half, cos_pi_div_two, sin_pi_div_two,
    sin_zero]
  ring

theorem qy_half (t : ℝ) : Teardrop.qy (π / 2) t = (cos t - sin t) / 2 := by
  rw [Teardrop.qy, Ay_half, Cy_half, Cy_half, cos_zero]
  ring

/-- The arc `A` at `θ = π/2`. -/
theorem A_half (t : ℝ) : Teardrop.A (π / 2) t = !₂[(cos t - 1) / 2, sin t / 2] := by
  rw [Teardrop.A_eq, Ax_half, Ay_half]

/-- The arc `C` at `θ = π/2`. -/
theorem C_half (t : ℝ) : Teardrop.C (π / 2) t = !₂[(sin t - 1) / 2, -cos t / 2] := by
  rw [Teardrop.C_eq, Cx_half, Cy_half]

/-- The corner path `q` at `θ = π/2`. -/
theorem q_half (t : ℝ) :
    Teardrop.q (π / 2) t = !₂[-1 / 2 - (cos t + sin t) / 2, (cos t - sin t) / 2] := by
  rw [Teardrop.q_eq, qx_half, qy_half]

/-- `A` lies on the circle of radius `1/2` about `(−1/2, 0)`. -/
theorem A_circle (t : ℝ) :
    (Teardrop.Ax (π / 2) t + 1 / 2) ^ 2 + Teardrop.Ay (π / 2) t ^ 2 = (1 / 2) ^ 2 := by
  rw [Ax_half, Ay_half]; nlinarith [sin_sq_add_cos_sq t]

/-- `C` lies on the circle of radius `1/2` about `(−1/2, 0)`. -/
theorem C_circle (t : ℝ) :
    (Teardrop.Cx (π / 2) t + 1 / 2) ^ 2 + Teardrop.Cy (π / 2) t ^ 2 = (1 / 2) ^ 2 := by
  rw [Cx_half, Cy_half]; nlinarith [sin_sq_add_cos_sq t]

/-- `q` lies on the circle of radius `1/√2` about `(−1/2, 0)`. -/
theorem q_circle (t : ℝ) :
    (Teardrop.qx (π / 2) t + 1 / 2) ^ 2 + Teardrop.qy (π / 2) t ^ 2 = (1 / √2) ^ 2 := by
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [qx_half, qy_half, h2]
  nlinarith [sin_sq_add_cos_sq t]

/-- The endpoints: `A` runs from `(0, 0)` to `(−1/2, 1/2)`, `C` from `(−1/2, −1/2)` to `(0, 0)`,
and `q` from `(−1, 1/2)` to `(−1, −1/2)`. -/
theorem endpoints :
    Teardrop.A (π / 2) 0 = !₂[0, 0] ∧ Teardrop.A (π / 2) (π / 2) = !₂[-1 / 2, 1 / 2] ∧
    Teardrop.C (π / 2) 0 = !₂[-1 / 2, -1 / 2] ∧ Teardrop.C (π / 2) (π / 2) = !₂[0, 0] ∧
    Teardrop.q (π / 2) 0 = !₂[-1, 1 / 2] ∧ Teardrop.q (π / 2) (π / 2) = !₂[-1, -1 / 2] := by
  simp only [A_half, C_half, q_half, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try congr 1) <;> (try norm_num)

theorem angle_half : Teardrop.Angle (π / 2) := ⟨le_rfl, by linarith [pi_pos]⟩

theorem mem_Icc_half {t : ℝ} (ht : t ∈ Icc 0 (π - π / 2)) : t ∈ Icc 0 (π / 2) := by
  rwa [show π - π / 2 = π / 2 by ring] at ht

/-- The left end of a slice: `x_L(y) = −1/2 − √(1/2 − y²)`. -/
theorem xL_half {y : ℝ} (hy : y ∈ Icc (-1 / 2) (1 / 2)) :
    Teardrop.xL (π / 2) y = -1 / 2 - √(1 / 2 - y ^ 2) := by
  obtain ⟨ht, hq⟩ := angle_half.uq_spec hy
  set t := Teardrop.uq (π / 2) y
  have ht' := mem_Icc_half ht
  rw [qy_half] at hq
  rw [Teardrop.xL, qx_half]
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, pi_pos])
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1, pi_pos], ht'.2⟩
  have e : 1 / 2 - y ^ 2 = ((cos t + sin t) / 2) ^ 2 := by
    rw [← hq]; nlinarith [sin_sq_add_cos_sq t]
  rw [e, Real.sqrt_sq (by positivity)]

/-- The right end of a slice: `x_R(y) = −1/2 + √(1/4 − y²)`. -/
theorem xR_half {y : ℝ} (hy : y ∈ Icc (-1 / 2) (1 / 2)) :
    Teardrop.xR (π / 2) y = -1 / 2 + √(1 / 4 - y ^ 2) := by
  rw [Teardrop.xR]
  split_ifs with h0
  · obtain ⟨ht, hA⟩ := angle_half.uA_spec ⟨h0, hy.2⟩
    set t := Teardrop.uA (π / 2) y
    have ht' := mem_Icc_half ht
    rw [Ay_half] at hA
    rw [Ax_half]
    have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1, pi_pos], ht'.2⟩
    have e : 1 / 4 - y ^ 2 = (cos t / 2) ^ 2 := by
      rw [← hA]; nlinarith [sin_sq_add_cos_sq t]
    rw [e, Real.sqrt_sq (by positivity)]
    ring
  · obtain ⟨ht, hC⟩ := angle_half.uC_spec ⟨hy.1, (not_le.1 h0).le⟩
    set t := Teardrop.uC (π / 2) y
    have ht' := mem_Icc_half ht
    rw [Cy_half] at hC
    rw [Cx_half]
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, pi_pos])
    have e : 1 / 4 - y ^ 2 = (sin t / 2) ^ 2 := by
      rw [← hC]; nlinarith [sin_sq_add_cos_sq t]
    rw [e, Real.sqrt_sq (by positivity)]
    ring

/-- **Remark 14.3.1** (slices): for `|y| < 1/2` the slice of `T_{π/2}` at height `y` is
`[−1/2 − √(1/2 − y²), −1/2 + √(1/4 − y²)]`. -/
theorem slice_half {y : ℝ} (hy : y ∈ Ioo (-1 / 2) (1 / 2)) :
    {x | !₂[x, y] ∈ teardrop (π / 2)} = Icc (-1 / 2 - √(1 / 2 - y ^ 2)) (-1 / 2 + √(1 / 4 - y ^ 2)) := by
  rw [angle_half.slice_eq hy, xL_half ⟨hy.1.le, hy.2.le⟩, xR_half ⟨hy.1.le, hy.2.le⟩]

/-- The half-disc of radius `1/2` about `(−1/2, 0)` on the side `x ≥ −1/2`. -/
def halfDisc : Set ℝ² := {p | -1 / 2 ≤ p 0 ∧ (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 ≤ 1 / 4}

/-- The `1/2 × 1` rectangle `[−1, −1/2] × [−1/2, 1/2]`. -/
def rect : Set ℝ² := {p | -1 ≤ p 0 ∧ p 0 ≤ -1 / 2 ∧ -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2}

/-- The circular segment cut from the disc of radius `1/√2` about `(−1/2, 0)` by `x = −1`. -/
def segment : Set ℝ² := {p | p 0 ≤ -1 ∧ (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 ≤ 1 / 2}

/-- **Remark 14.3.1** (shape): inside the open strip `|y| < 1/2`, the teardrop `T_{π/2}` is the
union of the half-disc, the `1/2 × 1` rectangle and the circular segment. -/
theorem mem_teardrop_half_iff {x y : ℝ} (hy : y ∈ Ioo (-1 / 2) (1 / 2)) :
    !₂[x, y] ∈ teardrop (π / 2) ↔ !₂[x, y] ∈ halfDisc ∪ rect ∪ segment := by
  have hs := slice_half hy
  have hmem : !₂[x, y] ∈ teardrop (π / 2) ↔
      x ∈ Icc (-1 / 2 - √(1 / 2 - y ^ 2)) (-1 / 2 + √(1 / 4 - y ^ 2)) := by
    rw [← hs]; rfl
  rw [hmem]
  have hy2 : y ^ 2 < 1 / 4 := by nlinarith [hy.1, hy.2]
  have hq1 : 1 / 2 ≤ √(1 / 2 - y ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hq0 : 0 ≤ √(1 / 4 - y ^ 2) := Real.sqrt_nonneg _
  simp only [halfDisc, rect, segment, mem_union, mem_ofPred_eq, mem_Icc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (-1 / 2) x with hx | hx
    · left; left
      refine ⟨hx, ?_⟩
      have : x + 1 / 2 ≤ √(1 / 4 - y ^ 2) := by linarith
      have h' := pow_le_pow_left₀ (by linarith) this 2
      rw [Real.sq_sqrt (by nlinarith)] at h'
      linarith
    rcases le_or_gt (-1) x with hx' | hx'
    · left; right
      exact ⟨hx', hx.le, hy.1.le, hy.2.le⟩
    · right
      refine ⟨hx'.le, ?_⟩
      have : -(x + 1 / 2) ≤ √(1 / 2 - y ^ 2) := by linarith
      have h' := pow_le_pow_left₀ (by linarith) this 2
      rw [Real.sq_sqrt (by nlinarith)] at h'
      nlinarith
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, -, -⟩) | ⟨h1, h2⟩)
    · refine ⟨by linarith [Real.sqrt_nonneg (1 / 2 - y ^ 2)], ?_⟩
      have : x + 1 / 2 ≤ √(1 / 4 - y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    · exact ⟨by linarith, by linarith⟩
    · refine ⟨?_, by linarith⟩
      have : -(x + 1 / 2) ≤ √(1 / 2 - y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith

/-- **Remark 14.3.1** (area): `|T_{π/2}| = π/8 + 1/2 + (π/8 − 1/4)`, the areas of the half-disc,
the rectangle and the circular segment. -/
theorem area_half :
    Tarea (π / 2) = π / 8 + 1 / 2 + (π / 8 - 1 / 4) ∧
      volume (teardrop (π / 2)) = ENNReal.ofReal (π / 8 + 1 / 2 + (π / 8 - 1 / 4)) := by
  have h : Tarea (π / 2) = π / 8 + 1 / 2 + (π / 8 - 1 / 4) := by
    rw [Monotonicity.Tarea_pi_div_two]; ring
  exact ⟨h, by rw [Teardrop.tearArea (π / 2) le_rfl (by linarith [pi_pos]), h]⟩

end AngledSofa.Paper.R1431
