import Sofa.SurfaceThm
import Sofa.SupportLipschitz
import Sofa.Motion

/-!
# Proposition 2.3.2 (Differential Gauss–Minkowski), as printed

**Proposition 2.3.2** (Differential Gauss–Minkowski). Let `K` be a convex body and
`a < x ≤ a + 2π`. Then `v^+_K` has bounded variation and
`v^+_K(x) − v^+_K(a) = ∫_{(a,x]} v_φ σ_K(dφ)`, i.e. `dv^+_K = v_φ σ_K` on `(a, a + 2π]`.

The surface area measure is sofa-formal's `Sofa.sigmaK K`, the Lebesgue–Stieltjes measure on
`ℝ` of `arcFn K t = v^+_K(t) · v_t + ∫_0^t h_K`. It is the `2π`-periodic lift of the measure
`σ_K` on `S¹` of (C3): its atoms are the face lengths (`Sofa.sigmaK_singleton`). On an interval
`(a, x]` with `x ≤ a + 2π` the lift and `σ_K` agree. The integral formula holds for every
`a ≤ x` (`Sofa.vtxP_sub_eq_setIntegral`, Baek's Theorem 5.2.2), in particular on
`(a, a + 2π]`. The statements hold for every compact nonempty `K`.

## Proof

The integral formula is sofa-formal's `Sofa.vtxP_sub_eq_setIntegral`. For the variation, as
printed: summing norms of increments over a partition bounds the variation by the total mass,
since `|v^+_K(y) − v^+_K(x)| = |∫_{(x,y]} v_φ dσ_K| ≤ σ_K((x, y])`
(`eVariationOn_le_of_dist_le`). The vertex `v^+_K` is right-continuous (Lemma 2.2.1), so the
measure `dv^+_K` determined by `dv^+_K((a, x]) = v^+_K(x) − v^+_K(a)` exists, and the formula
says that it is `v_φ σ_K`.

## Main statements

* `eVariationOn_le_of_dist_le`: a function whose increments are dominated by those of a
  monotone function `F` has variation at most `F(b) − F(a)` on `[a, b]`.
* `prop232_norm_sub_le`: `|v^+_K(y) − v^+_K(x)| ≤ σ_K((x, y])`.
* `prop232_eVariationOn_le`: `Var_{[a,b]} v^+_K ≤ σ_K((a, b])`.
* `prop232`: Proposition 2.3.2 (bounded variation, right continuity and the integral formula).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace EuclideanGeometry ENNReal

/-- A function whose increments on `[a, b]` are dominated by those of a function `F` that is
monotone on `[a, b]` has variation at most `F(b) − F(a)` on `[a, b]`. -/
theorem eVariationOn_le_of_dist_le {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {F : ℝ → ℝ}
    {a b : ℝ} (hF : MonotoneOn F (Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (f y) (f x) ≤ F y - F x) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (F b - F a) := by
  refine iSup_le fun ⟨n, w, hw, ws⟩ => ?_
  dsimp only
  have hstep : ∀ i, 0 ≤ F (w (i + 1)) - F (w i) := fun i =>
    sub_nonneg.2 (hF (ws i) (ws (i + 1)) (hw (Nat.le_succ i)))
  calc ∑ i ∈ Finset.range n, edist (f (w (i + 1))) (f (w i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (F (w (i + 1)) - F (w i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hd _ (ws i) _ (ws (i + 1)) (hw (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (F (w (i + 1)) - F (w i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => hstep i).symm
    _ = ENNReal.ofReal (F (w n) - F (w 0)) := by rw [Finset.sum_range_sub (fun i => F (w i))]
    _ ≤ ENNReal.ofReal (F b - F a) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : F (w n) ≤ F b :=
          hF (ws n) (right_mem_Icc.2 ((ws n).1.trans (ws n).2)) (ws n).2
        have h2 : F a ≤ F (w 0) :=
          hF (left_mem_Icc.2 ((ws 0).1.trans (ws 0).2)) (ws 0) (ws 0).1
        linarith

variable {K : Set ℝ²}

/-- `|v^+_K(y) − v^+_K(x)| ≤ σ_K((x, y])` for `x ≤ y`. -/
theorem prop232_norm_sub_le (hK : IsCompact K) (hne : K.Nonempty) {x y : ℝ} (hxy : x ≤ y) :
    ‖vtxP K y - vtxP K x‖ ≤ arcFn K y - arcFn K x := by
  rw [vtxP_sub_eq_setIntegral hK hne hxy]
  have hfin : sigmaK K (Ioc x y) < ∞ := lt_top_iff_ne_top.2 (sigmaK_Ioc_ne_top hK hne x y)
  have := norm_setIntegral_le_of_norm_le_const (μ := sigmaK K) (f := v) hfin
    (C := 1) (fun t _ => (norm_v t).le)
  rw [one_mul, Measure.real, sigmaK_Ioc_toReal hK hne hxy] at this
  exact this

/-- `Var_{[a,b]} v^+_K ≤ σ_K((a, b])`: the printed variation bound. -/
theorem prop232_eVariationOn_le (hK : IsCompact K) (hne : K.Nonempty) (a b : ℝ) :
    eVariationOn (vtxP K) (Icc a b) ≤ sigmaK K (Ioc a b) := by
  rw [sigmaK_Ioc hK hne]
  refine eVariationOn_le_of_dist_le ((arcFn_mono hK hne).monotoneOn _) fun x _ y _ hxy => ?_
  rw [dist_eq_norm]
  exact prop232_norm_sub_le hK hne hxy

/-- **Proposition 2.3.2** (Differential Gauss–Minkowski). For a compact nonempty `K` (in
particular a convex body) and `a < x ≤ a + 2π`: `v^+_K` has bounded variation on `[a, x]`, it is
right-continuous, and `v^+_K(x) − v^+_K(a) = ∫_{(a,x]} v_φ σ_K(dφ)`. The variation is at most
`σ_K((a, x])`. -/
theorem prop232 (hK : IsCompact K) (hne : K.Nonempty) {a x : ℝ} (hax : a < x)
    (_hx : x ≤ a + 2 * π) :
    BoundedVariationOn (vtxP K) (Icc a x) ∧
      eVariationOn (vtxP K) (Icc a x) ≤ sigmaK K (Ioc a x) ∧
      (∀ y, ContinuousWithinAt (vtxP K) (Ici y) y) ∧
      vtxP K x - vtxP K a = ∫ φ in Ioc a x, v φ ∂(sigmaK K) := by
  have hvar := prop232_eVariationOn_le hK hne a x
  exact ⟨ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hK hne a x) hvar, hvar,
    continuousWithinAt_vtxP hK hne, vtxP_sub_eq_setIntegral hK hne hax.le⟩

end AngledSofa.Paper
