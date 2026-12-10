import SofaProof.Obtuse.PatternI.C2063Arc
import SofaProof.Obtuse.PatternI.C2063Jac

/-!
# Theorem 20.6.3: null sets for the layer limits

Two auxiliary facts for the layer bounds in the proof of Theorem 20.6.3.

* `N2063.lipschitz_gamC`: the clamped arc-length parametrization `γ` of `∂K` is 1-Lipschitz.
* `N2063.volume_Psi_image_null`: for a 1-Lipschitz bounded curve `γ`, the radial map
  `Ψ(x, s) = o + (1 + s)(γ(x) − o)` sends `A × (−1, 0]` to a null set when `A` is null.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

namespace N2063

/-- The clamped arc-length parametrization `γ = gam ∘ clamp` is 1-Lipschitz on `ℝ`. -/
theorem lipschitz_gamC {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) :
    LipschitzWith 1 (A2063.gamC K) := by
  have h1 := lipschitzOn_gam hK hne A2063.na_le_nb
  have h2 : LipschitzWith 1 (A2063.clampA K) :=
    (LipschitzWith.id.min_const _).const_max _
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx := A2063.clampA_mem hK hne x
  have hy := A2063.clampA_mem hK hne y
  calc dist (A2063.gamC K x) (A2063.gamC K y)
      ≤ (1 : ℝ≥0) * dist (A2063.clampA K x) (A2063.clampA K y) := h1.dist_le_mul _ hx _ hy
    _ ≤ (1 : ℝ≥0) * dist x y := by
        have := h2.dist_le_mul x y
        simp only [NNReal.coe_one, one_mul] at this ⊢
        exact this

/-- **Radial images of null sets are null.** If `γ` is 1-Lipschitz with `‖γ(x) − o‖ ≤ R`, then
`Ψ(A × (−1, 0])` is Lebesgue-null whenever `A` is. -/
theorem volume_Psi_image_null {γ : ℝ → ℝ²} (hγ : LipschitzWith 1 γ) {o : ℝ²} {R : ℝ}
    (hR : ∀ x, ‖γ x - o‖ ≤ R) {A : Set ℝ} (hA : volume A = 0) :
    volume (J2063.Psi γ o '' (A ×ˢ Ioc (-1 : ℝ) 0)) = 0 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  set S : Set (ℝ × ℝ) := A ×ˢ Ioc (-1 : ℝ) 0 with hSdef
  have hS : volume S = 0 := by
    rw [hSdef, Measure.volume_eq_prod, Measure.prod_prod, hA, zero_mul]
  -- Work in coordinates, where both sides carry the sup metric.
  have hlip : LipschitzOnWith (1 + R).toNNReal (J2063.PsiC γ o) S := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    have hp2 := hp.2
    have hq2 := hq.2
    have hdx : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hds : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    have hγd : ‖γ p.1 - γ q.1‖ ≤ dist p.1 q.1 := by
      have := hγ.dist_le_mul p.1 q.1
      rwa [NNReal.coe_one, one_mul, dist_eq_norm] at this
    have key : ∀ i : Fin 2, |(o i + (1 + p.2) * (γ p.1 i - o i)) -
        (o i + (1 + q.2) * (γ q.1 i - o i))| ≤ (1 + R) * dist p q := by
      intro i
      have e : (o i + (1 + p.2) * (γ p.1 i - o i)) - (o i + (1 + q.2) * (γ q.1 i - o i)) =
          (1 + p.2) * (γ p.1 i - γ q.1 i) + (p.2 - q.2) * (γ q.1 i - o i) := by ring
      rw [e]
      have hi1 : |γ p.1 i - γ q.1 i| ≤ ‖γ p.1 - γ q.1‖ := by
        have := PiLp.norm_apply_le (γ p.1 - γ q.1) i
        rwa [Real.norm_eq_abs, PiLp.sub_apply] at this
      have hi2 : |γ q.1 i - o i| ≤ R := by
        have := PiLp.norm_apply_le (γ q.1 - o) i
        rw [Real.norm_eq_abs, PiLp.sub_apply] at this
        exact this.trans (hR _)
      have ha : |1 + p.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp2.1, hp2.2]
      calc |(1 + p.2) * (γ p.1 i - γ q.1 i) + (p.2 - q.2) * (γ q.1 i - o i)|
          ≤ |1 + p.2| * |γ p.1 i - γ q.1 i| + |p.2 - q.2| * |γ q.1 i - o i| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * dist p q + dist p q * R := by
            have hds' : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact hds
            exact add_le_add
              (mul_le_mul ha (hi1.trans (hγd.trans hdx)) (abs_nonneg _) zero_le_one)
              (mul_le_mul hds' hi2 (abs_nonneg _) dist_nonneg)
        _ = (1 + R) * dist p q := by ring
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (key 0) (key 1)
  have h := hlip.hausdorffMeasure_image_le (d := 2) zero_le_two
  rw [hausdorffMeasure_prod_real, hS, mul_zero] at h
  rw [J2063.volume_eq_coord, ← J2063.image_PsiC]
  exact le_antisymm h zero_le

end N2063

end AngledSofa.Obtuse.PatternI.C2076
