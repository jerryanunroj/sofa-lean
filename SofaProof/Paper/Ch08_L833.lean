import SofaProof.Acute.Setup
import Sofa.ArmLength

/-!
# Lemma 8.3.3: a square in a rotating frame

**Lemma 8.3.3 (A square in a rotating frame).** Let `u = u_{t+t₀}`, `v = v_{t+t₀}` and write a
Lipschitz displacement as `w = p u + z v`. Almost everywhere,

  `p'² − p² + w × w' = (p' − z)² + (p z)'`.                                         (8.7)

In particular, if `D` is a nonzero solution of `D'' + D = 0`, then between its zeros

  `p'² − p² = (p' − (D'/D) p)² + ((D'/D) p²)'`.                                     (8.8)

If `p` vanishes at a zero of `D`, the boundary term there is zero.

## Formalization

* `lemma833_hasDerivAt`, `lemma833_pointwise`: at every time where `p` and `z` are differentiable,
  `w = p u_{t+t₀} + z v_{t+t₀}` has derivative `w' = (p' − z) u + (z' + p) v` and (8.7) holds.
* `lemma833`: (8.7) almost everywhere, for Lipschitz `p` and `z` (Rademacher), with `deriv`.
* `lemma833_D`: (8.8) at every time where `D ≠ 0` and `p` is differentiable. Here `D` is any
  solution of `D'' + D = 0`, encoded by `D' = D₁` and `D₁' = −D` everywhere; between two zeros
  of `D` means exactly at points with `D ≠ 0`.
* `lemma833_boundary`: if `D` is a nonzero solution (`D ≢ 0`), `p` is Lipschitz and `p` vanishes
  at a zero `t₁` of `D`, then the boundary term `(D'/D) p²` tends to `0` at `t₁`.

`×` is `Acute.cross`, `u_φ = (cos φ, sin φ)`, `v_φ = (−sin φ, cos φ)` (`Sofa.u`, `Sofa.v`).

## Proof (as printed)

Since `w' = (p' − z) u + (z' + p) v`, the first identity follows by taking the determinant with
`w`. For the second take `w = (p/D)(D u + D' v)`; the vector in parentheses is constant, so
`w × w' = 0` (we verify (8.8) directly by differentiating the quotient, which is the same
computation). At a common zero, `p = O(D)` by Lipschitz continuity and the simplicity of the
zero (`D'(t₁) ≠ 0`, since `D² + D'²` is constant and `D ≢ 0`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa Filter Topology AngledSofa.Acute
open scoped NNReal

/-- The displacement `w = p u_{t+t₀} + z v_{t+t₀}` of Lemma 8.3.3. -/
def lemma833W (t₀ : ℝ) (p z : ℝ → ℝ) (t : ℝ) : ℝ² := p t • u (t + t₀) + z t • v (t + t₀)

/-- The determinant of two vectors written in the frame `(u_φ, v_φ)`. -/
theorem lemma833_cross_frame (φ a b c d : ℝ) :
    cross (a • u φ + b • v φ) (c • u φ + d • v φ) = a * d - b * c := by
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_zero, u_coord_one,
    v_coord_zero, v_coord_one]
  linear_combination (a * d - b * c) * sin_sq_add_cos_sq φ

/-- The velocity of `w` in the rotating frame: `w' = (p' − z) u + (z' + p) v`. -/
theorem lemma833_hasDerivAt {t₀ t p' z' : ℝ} {p z : ℝ → ℝ} (hp : HasDerivAt p p' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (lemma833W t₀ p z)
      ((p' - z t) • u (t + t₀) + (z' + p t) • v (t + t₀)) t := by
  have hu : HasDerivAt (fun s => u (s + t₀)) (v (t + t₀)) t := by
    exact (hasDerivAt_u (t + t₀)).comp_add_const t t₀
  have hv : HasDerivAt (fun s => v (s + t₀)) (-u (t + t₀)) t := by
    exact (hasDerivAt_v (t + t₀)).comp_add_const t t₀
  refine ((hp.smul hu).add (hz.smul hv)).congr_deriv ?_
  simp only [smul_neg, sub_smul, add_smul]
  abel

/-- **Lemma 8.3.3**, (8.7) at a point of differentiability:
`p'² − p² + w × w' = (p' − z)² + (p z)'`. -/
theorem lemma833_pointwise {t₀ t p' z' : ℝ} {p z : ℝ → ℝ} (hp : HasDerivAt p p' t)
    (hz : HasDerivAt z z' t) :
    p' ^ 2 - p t ^ 2 + cross (lemma833W t₀ p z t) (deriv (lemma833W t₀ p z) t) =
      (p' - z t) ^ 2 + deriv (fun s => p s * z s) t := by
  rw [(lemma833_hasDerivAt (t₀ := t₀) hp hz).deriv,
    show deriv (fun s => p s * z s) t = _ from (hp.mul hz).deriv, lemma833W,
    lemma833_cross_frame]
  ring

/-- **Lemma 8.3.3**, (8.7) almost everywhere for a Lipschitz displacement:
`p'² − p² + w × w' = (p' − z)² + (p z)'` a.e. -/
theorem lemma833 {t₀ : ℝ} {p z : ℝ → ℝ} {Lp Lz : ℝ≥0} (hp : LipschitzWith Lp p)
    (hz : LipschitzWith Lz z) :
    ∀ᵐ t, deriv p t ^ 2 - p t ^ 2 + cross (lemma833W t₀ p z t) (deriv (lemma833W t₀ p z) t) =
      (deriv p t - z t) ^ 2 + deriv (fun s => p s * z s) t := by
  filter_upwards [hp.ae_differentiableAt_real, hz.ae_differentiableAt_real] with t hpt hzt
  exact lemma833_pointwise hpt.hasDerivAt hzt.hasDerivAt

/-- **Lemma 8.3.3**, (8.8): if `D'' + D = 0` and `D(t) ≠ 0`, then at every point of
differentiability of `p`, `p'² − p² = (p' − (D'/D) p)² + ((D'/D) p²)'`. -/
theorem lemma833_D {D D₁ p : ℝ → ℝ} {t p' : ℝ} (hD : ∀ x, HasDerivAt D (D₁ x) x)
    (hD₁ : ∀ x, HasDerivAt D₁ (-D x) x) (hDt : D t ≠ 0) (hp : HasDerivAt p p' t) :
    ∃ e : ℝ, HasDerivAt (fun s => D₁ s / D s * p s ^ 2) e t ∧
      p' ^ 2 - p t ^ 2 = (p' - D₁ t / D t * p t) ^ 2 + e := by
  refine ⟨_, ((hD₁ t).div (hD t) hDt).mul (hp.pow 2), ?_⟩
  simp only [Pi.div_apply]
  field_simp
  ring

/-- A nonzero solution of `D'' + D = 0` has only simple zeros. -/
theorem lemma833_simple_zero {D D₁ : ℝ → ℝ} (hD : ∀ x, HasDerivAt D (D₁ x) x)
    (hD₁ : ∀ x, HasDerivAt D₁ (-D x) x) (hne : ∃ x, D x ≠ 0) {t₁ : ℝ} (h0 : D t₁ = 0) :
    D₁ t₁ ≠ 0 := by
  intro h1
  -- the energy `D² + D₁²` is constant
  have hE : ∀ x, HasDerivAt (fun s => D s ^ 2 + D₁ s ^ 2) 0 x := fun x => by
    refine (((hD x).pow 2).add ((hD₁ x).pow 2)).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun x => (hE x).differentiableAt) (fun x => (hE x).deriv)
  obtain ⟨x, hx⟩ := hne
  have := hc x t₁
  simp only [h0, h1] at this
  have : D x ^ 2 = 0 := by nlinarith [sq_nonneg (D₁ x), sq_nonneg (D x)]
  exact hx (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

/-- **Lemma 8.3.3**, boundary term: if `D ≢ 0` solves `D'' + D = 0`, `p` is Lipschitz and `p`
vanishes at a zero `t₁` of `D`, then `(D'/D) p² → 0` at `t₁`. -/
theorem lemma833_boundary {D D₁ p : ℝ → ℝ} {L : ℝ≥0} (hD : ∀ x, HasDerivAt D (D₁ x) x)
    (hD₁ : ∀ x, HasDerivAt D₁ (-D x) x) (hne : ∃ x, D x ≠ 0) (hp : LipschitzWith L p)
    {t₁ : ℝ} (h0 : D t₁ = 0) (hp0 : p t₁ = 0) :
    Tendsto (fun s => D₁ s / D s * p s ^ 2) (𝓝[≠] t₁) (𝓝 0) := by
  have h1 := lemma833_simple_zero hD hD₁ hne h0
  -- `(t − t₁)/D(t) → 1/D'(t₁)`
  have hsl : Tendsto (slope D t₁) (𝓝[≠] t₁) (𝓝 (D₁ t₁)) := (hD t₁).tendsto_slope
  have hq : Tendsto (fun s => (slope D t₁ s)⁻¹) (𝓝[≠] t₁) (𝓝 (D₁ t₁)⁻¹) := hsl.inv₀ h1
  have hD₁c : Tendsto D₁ (𝓝[≠] t₁) (𝓝 (D₁ t₁)) :=
    ((hD₁ t₁).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun s => s - t₁) (𝓝[≠] t₁) (𝓝 0) := by
    have : Tendsto (fun s => s - t₁) (𝓝 t₁) (𝓝 (t₁ - t₁)) :=
      (continuous_id.sub continuous_const).tendsto t₁
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun s => (L : ℝ) ^ 2 * |D₁ s| * |s - t₁| * |(slope D t₁ s)⁻¹|)
      (𝓝[≠] t₁) (𝓝 ((L : ℝ) ^ 2 * |D₁ t₁| * |0| * |(D₁ t₁)⁻¹|)) :=
    ((tendsto_const_nhds.mul hD₁c.abs).mul hlin.abs).mul hq.abs
  rw [abs_zero, mul_zero, zero_mul] at hbound
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - t₁ ≠ 0 := sub_ne_zero.2 hs
  have hpl : |p s| ≤ L * |s - t₁| := by
    have := hp.dist_le_mul s t₁
    rwa [Real.dist_eq, Real.dist_eq, hp0, sub_zero] at this
  rw [Real.norm_eq_abs, slope_def_field, h0, sub_zero, inv_div, abs_mul, abs_div, abs_pow]
  by_cases hDs : D s = 0
  · simp [hDs]
  · have hDa : 0 < |D s| := abs_pos.2 hDs
    rw [abs_div]
    have hp2 : |p s| ^ 2 ≤ (L * |s - t₁|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpl 2
    have ha : 0 < |s - t₁| := abs_pos.2 hs'
    rw [div_mul_eq_mul_div, div_le_iff₀ hDa]
    have e : (L : ℝ) ^ 2 * |D₁ s| * |s - t₁| * (|s - t₁| / |D s|) * |D s| =
        |D₁ s| * (L * |s - t₁|) ^ 2 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hp2 (abs_nonneg _)

end AngledSofa.Paper
