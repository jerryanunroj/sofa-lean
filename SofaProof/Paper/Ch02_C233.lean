import SofaProof.Paper.Ch02_P232
import SofaProof.Paper.Ch02ProductRule
import Sofa.CurveArea
import Sofa.PolyCap

/-!
# Corollary 2.3.3, as printed

**Corollary 2.3.3.** For every convex body `K` the support function is Lipschitz, with
one-sided derivatives `(h_K)'_±(φ) = v^±_K(φ) · v_φ`. Moreover, on every `(a, b]`,
`d(v^+_K(φ) · v_φ) = σ_K − h_K(φ) dφ`.

The function `F(φ) = v^+_K(φ) · v_φ` is right-continuous and of bounded variation on `[a, b]`
(`cor233_boundedVariationOn`, `cor233_rightContOn`), so its Lebesgue–Stieltjes measure `dF` on
`(a, b]` exists (`Paper.lsIntegral`, Lemma 2.3.1's file). The identity of measures is stated on
the intervals `(u, x] ⊆ (a, b]`, which determine a finite signed measure on `(a, b]`:
`dF((u, x]) = F(x) − F(u) = σ_K((u, x]) − ∫_u^x h_K` (`cor233_measure`, `cor233_lsIntegral`).

The surface area measure is sofa-formal's `Sofa.sigmaK` (see `Ch02_P232.lean`). Everything holds
for every compact nonempty `K`.

## Proof

The Lipschitz bound and the one-sided derivatives are sofa-formal's `Sofa.lipschitzWith_supportFn`
and `Sofa.hasDerivWithinAt_supportFn_Ioi`, `_Iio` (whose values `m^±_K(φ)` are `v^±_K(φ) · v_φ`).
The measure identity is the definition of `σ_K` as the Stieltjes measure of
`arcFn K = F + ∫_0 h_K` (`Sofa.arcFn_sub`, `Sofa.sigmaK_Ioc_toReal`). The variation of `F` is
bounded by `σ_K((a, b]) + R(b − a)` with `|h_K| ≤ R`.

## Main statements

* `cor233_lipschitz`, `cor233_deriv_right`, `cor233_deriv_left`.
* `cor233_measure`: `F(x) − F(u) = σ_K((u, x]) − ∫_u^x h_K` for `u ≤ x`.
* `cor233_boundedVariationOn`, `cor233_rightContOn`, `cor233_lsIntegral`.
* `cor233`: the combined statement.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace EuclideanGeometry ENNReal

variable {K : Set ℝ²}

/-- **Corollary 2.3.3**: the support function is Lipschitz. -/
theorem cor233_lipschitz (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L, LipschitzWith L (supportFn K) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK hne
  exact ⟨_, lipschitzWith_supportFn hK hne hR0 hR⟩

/-- **Corollary 2.3.3**: `(h_K)'_+(φ) = v^+_K(φ) · v_φ`. -/
theorem cor233_deriv_right (hK : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    HasDerivWithinAt (supportFn K) ⟪vtxP K φ, v φ⟫ (Ioi φ) φ := by
  rw [inner_vtxP_v]; exact hasDerivWithinAt_supportFn_Ioi hK hne φ

/-- **Corollary 2.3.3**: `(h_K)'_-(φ) = v^-_K(φ) · v_φ`. -/
theorem cor233_deriv_left (hK : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    HasDerivWithinAt (supportFn K) ⟪vtxM K φ, v φ⟫ (Iio φ) φ := by
  rw [inner_vtxM_v]; exact hasDerivWithinAt_supportFn_Iio hK hne φ

/-- **Corollary 2.3.3**: `d(v^+_K(φ) · v_φ) = σ_K − h_K dφ`, on the intervals `(u, x]`. -/
theorem cor233_measure (hK : IsCompact K) (hne : K.Nonempty) {u x : ℝ} (hux : u ≤ x) :
    ⟪vtxP K x, v x⟫ - ⟪vtxP K u, v u⟫ =
      (sigmaK K (Ioc u x)).toReal - ∫ φ in u..x, supportFn K φ := by
  rw [sigmaK_Ioc_toReal hK hne hux, arcFn_sub hK hne]
  ring

/-- `F(φ) = v^+_K(φ) · v_φ` is right-continuous. -/
theorem cor233_rightContOn (hK : IsCompact K) (hne : K.Nonempty) (a b : ℝ) :
    RightContOn (fun φ => ⟪vtxP K φ, v φ⟫) a b := fun x _ =>
  (continuousWithinAt_vtxP hK hne x).inner continuous_v.continuousWithinAt

/-- `F(φ) = v^+_K(φ) · v_φ` has bounded variation on every `[a, b]`. -/
theorem cor233_boundedVariationOn (hK : IsCompact K) (hne : K.Nonempty) (a b : ℝ) :
    BoundedVariationOn (fun φ => ⟪vtxP K φ, v φ⟫) (Icc a b) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK hne
  have hbd : ∀ s, ‖supportFn K s‖ ≤ R := fun s => by
    rw [Real.norm_eq_abs]; exact abs_supportFn_le hK hne hR s
  have hmono : MonotoneOn (fun φ => arcFn K φ + R * φ) (Icc a b) := fun x _ y _ hxy => by
    have := arcFn_mono hK hne hxy
    nlinarith
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_of_dist_le hmono ?_)
  intro x _ y _ hxy
  have h := cor233_measure hK hne hxy
  rw [sigmaK_Ioc_toReal hK hne hxy] at h
  have hint : |∫ φ in x..y, supportFn K φ| ≤ R * (y - x) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
      (fun s _ => hbd s)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at this
  have harc := arcFn_mono hK hne hxy
  rw [Real.dist_eq, h]
  calc |arcFn K y - arcFn K x - ∫ φ in x..y, supportFn K φ|
      ≤ |arcFn K y - arcFn K x| + |∫ φ in x..y, supportFn K φ| := abs_sub _ _
    _ ≤ arcFn K y + R * y - (arcFn K x + R * x) := by
        rw [abs_of_nonneg (sub_nonneg.2 harc)]; linarith

/-- **Corollary 2.3.3**, the measure form: the Lebesgue–Stieltjes measure `dF` of
`F(φ) = v^+_K(φ) · v_φ` on `(a, b]` gives every `(u, x] ⊆ (a, b]` the mass
`σ_K((u, x]) − ∫_u^x h_K`. -/
theorem cor233_lsIntegral (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a ≤ b)
    {u x : ℝ} (hau : a ≤ u) (hux : u ≤ x) (hxb : x ≤ b) :
    lsIntegral hab (cor233_boundedVariationOn hK hne a b) (cor233_rightContOn hK hne a b)
        ((Ioc u x).indicator 1) =
      (sigmaK K (Ioc u x)).toReal - ∫ φ in u..x, supportFn K φ := by
  rw [lsIntegral_indicator_Ioc hab _ _ hau hux hxb]
  exact cor233_measure hK hne hux

/-- **Corollary 2.3.3**, combined: `h_K` is Lipschitz with one-sided derivatives
`v^±_K(φ) · v_φ`, and `d(v^+_K(φ) · v_φ) = σ_K − h_K dφ` on every `(a, b]`. -/
theorem cor233 (hK : IsCompact K) (hne : K.Nonempty) :
    (∃ L, LipschitzWith L (supportFn K)) ∧
      (∀ φ, HasDerivWithinAt (supportFn K) ⟪vtxP K φ, v φ⟫ (Ioi φ) φ ∧
        HasDerivWithinAt (supportFn K) ⟪vtxM K φ, v φ⟫ (Iio φ) φ) ∧
      (∀ a b, BoundedVariationOn (fun φ => ⟪vtxP K φ, v φ⟫) (Icc a b) ∧
        RightContOn (fun φ => ⟪vtxP K φ, v φ⟫) a b) ∧
      (∀ u x, u ≤ x → ⟪vtxP K x, v x⟫ - ⟪vtxP K u, v u⟫ =
        (sigmaK K (Ioc u x)).toReal - ∫ φ in u..x, supportFn K φ) :=
  ⟨cor233_lipschitz hK hne, fun φ => ⟨cor233_deriv_right hK hne φ, cor233_deriv_left hK hne φ⟩,
    fun a b => ⟨cor233_boundedVariationOn hK hne a b, cor233_rightContOn hK hne a b⟩,
    fun _ _ h => cor233_measure hK hne h⟩

end AngledSofa.Paper
