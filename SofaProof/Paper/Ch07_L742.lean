import SofaProof.Acute.ODE

/-!
# Lemma 7.4.2 (Mean speed of a projected arc), on `z ≥ 0` as printed

**Lemma 7.4.2.** For `z ≥ 0` put `D_z(v) = (1 + z + (1 − z) v²)/2` and
`M(z) = (∫_0^1 dv / D_z(v))⁻¹`. Then `M(cos y) = sin y / y` for `0 ≤ y ≤ π/2`, with the value
one at zero. The function `M` is increasing and concave, with tangent `(2 + z)/3` at `z = 1`.
On `[0, 1]`, `M'(z)/M(z) ≥ 1/(2 + z)` and `(2 + z)/M(z) ≤ 2/M(0) = π` (7.2).

The printed lemma defines `M` for `z ≥ 0`, so "increasing and concave" is a statement on
`[0, ∞)`. `Acute.Lemma742` (`Acute/Interfaces.lean`, proved by `Acute.lemma742`) states
monotonicity and concavity on `[0, 1]` only, which is all the later chapters use. This file
proves them on `[0, ∞)`:

* `lem742_strictMonoOn`: `M` is strictly increasing on `[0, ∞)`;
* `lem742_concaveOn`: `M` is concave on `[0, ∞)`;
* `lem742`: the whole printed statement, with these two parts on `[0, ∞)`.

The proof is the printed one, as in `Acute/ODEMeanSpeed.lean`: `M` lies below each of its
tangent lines (`Acute.ODE.Mz_le_tangent`, the variational formula for the harmonic mean), and
that inequality holds for all `z, z₀ ≥ −1/2`. The tangent `(2 + z)/3` at `z = 1` is the
statement `M(1) = 1`, `M'(1) = 1/3`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set AngledSofa.Acute AngledSofa.Acute.ODE

/-- **Lemma 7.4.2**: `M` is strictly increasing on `[0, ∞)`. -/
theorem lem742_strictMonoOn : StrictMonoOn meanM (Ici 0) := by
  rw [meanM_eq_Mz]
  intro x hx y hy hxy
  have hx' : -1 / 2 ≤ x := by have : (0 : ℝ) ≤ x := hx; linarith
  have hy' : -1 / 2 ≤ y := by have : (0 : ℝ) ≤ y := hy; linarith
  have h := Mz_le_tangent hx' hy'
  have hk : 0 < Mz y ^ 2 * Jz y := mul_pos (pow_pos (Mz_pos hy') 2) (Jz_pos hy')
  nlinarith

/-- **Lemma 7.4.2**: `M` is concave on `[0, ∞)`. -/
theorem lem742_concaveOn : ConcaveOn ℝ (Ici 0) meanM := by
  rw [meanM_eq_Mz]
  refine ⟨convex_Ici 0, fun x hx y hy α β hα hβ hαβ => ?_⟩
  set z := α • x + β • y
  have hz : z ∈ Ici (0 : ℝ) := convex_Ici 0 hx hy hα hβ hαβ
  have hge : ∀ w ∈ Ici (0 : ℝ), -1 / 2 ≤ w := fun w hw => by
    have : (0 : ℝ) ≤ w := hw; linarith
  have h1 := Mz_le_tangent (z := x) (hge x hx) (hge z hz)
  have h2 := Mz_le_tangent (z := y) (hge y hy) (hge z hz)
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  have h4 := mul_le_mul_of_nonneg_left h2 hβ
  simp only [smul_eq_mul] at hz ⊢
  have hzdef : z = α * x + β * y := rfl
  have : α * (Mz z + Mz z ^ 2 * Jz z * (x - z)) + β * (Mz z + Mz z ^ 2 * Jz z * (y - z)) =
      Mz z := by
    rw [hzdef]; linear_combination (Mz z + Mz z ^ 2 * Jz z * (-(α * x) - β * y)) * hαβ
  linarith

/-- **Lemma 7.4.2** as printed: `M(cos y) = sin y / y` for `0 < y ≤ π/2` and `M(cos 0) = 1`;
`M` is strictly increasing and concave on `[0, ∞)`, with tangent line `(2 + z)/3` at `z = 1`
(`M(1) = 1`, `M'(1) = 1/3`); and on `[0, 1]`, `M'/M ≥ 1/(2 + z)` and
`(2 + z)/M(z) ≤ 2/M(0) = π`. -/
theorem lem742 :
    (∀ y ∈ Ioc 0 (π / 2), meanM (cos y) = sin y / y) ∧ meanM (cos 0) = 1 ∧
      StrictMonoOn meanM (Ici 0) ∧ ConcaveOn ℝ (Ici 0) meanM ∧
      meanM 1 = (2 + 1) / 3 ∧ HasDerivAt meanM (1 / 3) 1 ∧
      2 / meanM 0 = π ∧
      ∀ z ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ meanM z ∧
        1 / (2 + z) ≤ deriv meanM z / meanM z ∧ (2 + z) / meanM z ≤ π := by
  obtain ⟨hcos, hone, -, -, hder, h72⟩ := lemma742
  refine ⟨hcos, by rw [cos_zero]; exact hone, lem742_strictMonoOn, lem742_concaveOn,
    by rw [hone]; norm_num, hder, ?_, h72⟩
  rw [meanM_eq_Mz, Mz_zero]
  field_simp
