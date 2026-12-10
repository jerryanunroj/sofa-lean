import SofaProof.Obtuse.PatternI.P2086Cmp2

/-!
# Lemma 20.8.3 (Comparison from opposite ends), as printed

Let `0 < h < 1` and `H = 1/(2 − h)`. Suppose `U`, `V` are nonnegative absolutely continuous
functions on `[0, L]` satisfying (20.14),

  `U' + hU ≤ −1 + 2V` on `{U > 0}`,   `−V' + hV ≤ −1 + 2U` on `{V > 0}`,

almost everywhere. Write `a = max{U(0), V(L)} < H`.

* (a) If `L < π/4`, then `U, V < H` throughout.
* (b) If `U, V < H` throughout and `2a ≤ L`, then `U = V = 0` on `[a, L − a]`. On the left half
  `V ≤ ha/2`, and on the right half `U ≤ ha/2`.

The derivative in (20.14) is `deriv` (an absolutely continuous function is differentiable almost
everywhere), and "almost everywhere on `{U > 0}`" is `∀ᵐ t, t ∈ (0, L) → 0 < U t → …`.

The proofs instantiate the comparison tools of Section 20.8 with the time scale `s = 1`:
`P2086.quarter_turn` (the quarter-turn comparison of Lemma 7.4.1) applied to the excesses
`A = (U − C)⁺`, `B = (V − C)⁺` for `a < C < H`, as in the printed proof of (a), and
`P2086.linear_compare` (the ratio comparison with the piecewise linear pair `u = (a − y)⁺`,
`w = hu/2`, reflected on the right half) for (b).

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20L2083.lem2083a`: **Lemma 20.8.3(a)**.
* `AngledSofa.Obtuse.PatternI.Ch20L2083.lem2083b`: **Lemma 20.8.3(b)**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2083

open Real Set MeasureTheory Filter Topology AngledSofa.Obtuse.PatternI.P2086
open scoped Interval

/-- The excess `(f − C)⁺` of a function satisfying the first inequality of (20.14) satisfies
`A' + hA ≤ 2B` a.e., where `B = (g − C)⁺` and `(2 − h) C ≤ 1`. -/
theorem excess_ineq {f g : ℝ → ℝ} {L h C : ℝ} (hf : AbsolutelyContinuousOnInterval f 0 L)
    (hL : 0 ≤ L) (hC : (2 - h) * C ≤ 1)
    (hd : ∀ᵐ t, t ∈ Ioo 0 L → 0 < f t → deriv f t + h * f t ≤ -1 + 2 * g t) (hC0 : 0 ≤ C) :
    ∀ᵐ t, t ∈ Ioo 0 L →
      1 * deriv (fun t => max (f t - C) 0) t + h * max (f t - C) 0 ≤ 2 * max (g t - C) 0 := by
  filter_upwards [hd, hf.ae_differentiableAt] with t h1 hdf ht
  have htI : t ∈ uIcc 0 L := by rw [uIcc_of_le hL]; exact Ioo_subset_Icc_self ht
  have hdF := (hdf htI).hasDerivAt
  have hF : HasDerivAt (fun t => f t - C) (deriv f t - 0) t := hdF.sub (hasDerivAt_const t C)
  have hB : g t - C ≤ max (g t - C) 0 := le_max_left _ _
  have hB0 : 0 ≤ max (g t - C) 0 := le_max_right _ _
  rcases lt_trichotomy (f t - C) 0 with hneg | hzero | hpos
  · rw [(hasDerivAt_posPart_of_neg hF.continuousAt hneg).deriv, max_eq_right hneg.le]
    linarith
  · rw [deriv_posPart_of_nonpos (f := fun t => _ - C) hzero.le, max_eq_right hzero.le]
    linarith
  · rw [(hasDerivAt_posPart_of_pos hF hpos).deriv, max_eq_left hpos.le]
    have k := h1 ht (by linarith)
    nlinarith

/-- **Lemma 20.8.3(a)** (comparison from opposite ends, short interval). Let `0 < h < 1`,
`H = 1/(2 − h)`, and let `U, V ≥ 0` be absolutely continuous on `[0, L]` and satisfy (20.14)
a.e. If `a = max{U(0), V(L)} < H` and `L < π/4`, then `U, V < H` on `[0, L]`. -/
theorem lem2083a {h L : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {U V : ℝ → ℝ}
    (hU : AbsolutelyContinuousOnInterval U 0 L) (hV : AbsolutelyContinuousOnInterval V 0 L)
    (hU0 : ∀ t ∈ Icc 0 L, 0 ≤ U t) (_hV0 : ∀ t ∈ Icc 0 L, 0 ≤ V t)
    (hdU : ∀ᵐ t, t ∈ Ioo 0 L → 0 < U t → deriv U t + h * U t ≤ -1 + 2 * V t)
    (hdV : ∀ᵐ t, t ∈ Ioo 0 L → 0 < V t → -deriv V t + h * V t ≤ -1 + 2 * U t)
    (ha : max (U 0) (V L) < 1 / (2 - h)) (hL : L < π / 4) :
    ∀ t ∈ Icc 0 L, U t < 1 / (2 - h) ∧ V t < 1 / (2 - h) := by
  intro t ht
  have hL0 : 0 ≤ L := ht.1.trans ht.2
  set H := 1 / (2 - h) with hH
  have h2 : 0 < 2 - h := by linarith
  have hHm : (2 - h) * H = 1 := by rw [hH]; field_simp
  set a := max (U 0) (V L) with hadef
  have ha0 : 0 ≤ a := (hU0 0 ⟨le_rfl, hL0⟩).trans (le_max_left _ _)
  set C := (a + H) / 2 with hC
  have hCH : C < H := by rw [hC]; linarith
  have haC : a < C := by rw [hC]; linarith
  have hC0 : 0 ≤ C := by linarith
  have h2C : (2 - h) * C ≤ 1 := by nlinarith
  -- the reflected second inequality, in the form `−B' + hB ≤ 2A`
  have hdB : ∀ᵐ t, t ∈ Ioo 0 L →
      -(1 * deriv (fun t => max (V t - C) 0) t) + h * max (V t - C) 0 ≤
        2 * max (U t - C) 0 := by
    filter_upwards [hdV, hV.ae_differentiableAt] with t h1 hdf ht
    have htI : t ∈ uIcc 0 L := by rw [uIcc_of_le hL0]; exact Ioo_subset_Icc_self ht
    have hdF := (hdf htI).hasDerivAt
    have hF : HasDerivAt (fun t => V t - C) (deriv V t - 0) t := hdF.sub (hasDerivAt_const t C)
    have hB : U t - C ≤ max (U t - C) 0 := le_max_left _ _
    have hB0 : 0 ≤ max (U t - C) 0 := le_max_right _ _
    rcases lt_trichotomy (V t - C) 0 with hneg | hzero | hpos
    · rw [(hasDerivAt_posPart_of_neg hF.continuousAt hneg).deriv, max_eq_right hneg.le]
      linarith
    · rw [deriv_posPart_of_nonpos (f := fun t => _ - C) hzero.le, max_eq_right hzero.le]
      linarith
    · rw [(hasDerivAt_posPart_of_pos hF hpos).deriv, max_eq_left hpos.le]
      have k := h1 ht (by linarith)
      nlinarith
  have hAc : AbsolutelyContinuousOnInterval (fun t => U t - C) 0 L :=
    hU.fun_sub (ac_of_contDiff contDiff_const)
  have hBc : AbsolutelyContinuousOnInterval (fun t => V t - C) 0 L :=
    hV.fun_sub (ac_of_contDiff contDiff_const)
  have hUa : U 0 - C < 0 := by have := le_max_left (U 0) (V L); linarith
  have hVa : V L - C < 0 := by have := le_max_right (U 0) (V L); linarith
  have key := quarter_turn (A := fun t => max (U t - C) 0) (B := fun t => max (V t - C) 0)
    hL0 one_pos hh0.le (ac_posPart hAc) (ac_posPart hBc) (fun t _ => le_max_right _ _)
    (fun t _ => le_max_right _ _) (max_eq_right hUa.le) (max_eq_right hVa.le)
    (excess_ineq hU hL0 h2C hdU hC0) hdB (by linarith)
  obtain ⟨hAt, hBt⟩ := key t ht
  have h1 : U t - C ≤ 0 := by rw [← hAt]; exact le_max_left _ _
  have h2' : V t - C ≤ 0 := by rw [← hBt]; exact le_max_left _ _
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 20.8.3(b)** (comparison from opposite ends, long interval). Let `0 < h < 1`,
`H = 1/(2 − h)`, and let `U, V ≥ 0` be absolutely continuous on `[0, L]` and satisfy (20.14)
a.e. (on the interval `[0, L]`, `L > 0`), with `a = max{U(0), V(L)} < H`. If `U, V < H` throughout and `2a ≤ L`, then `U = V = 0` on
`[a, L − a]`, `V ≤ ha/2` on the left half `[0, L/2]` and `U ≤ ha/2` on the right half
`[L/2, L]`. -/
theorem lem2083b {h L : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hL : 0 < L) {U V : ℝ → ℝ}
    (hU : AbsolutelyContinuousOnInterval U 0 L) (hV : AbsolutelyContinuousOnInterval V 0 L)
    (hU0 : ∀ t ∈ Icc 0 L, 0 ≤ U t) (hV0 : ∀ t ∈ Icc 0 L, 0 ≤ V t)
    (hdU : ∀ᵐ t, t ∈ Ioo 0 L → 0 < U t → deriv U t + h * U t ≤ -1 + 2 * V t)
    (hdV : ∀ᵐ t, t ∈ Ioo 0 L → 0 < V t → -deriv V t + h * V t ≤ -1 + 2 * U t)
    (ha : max (U 0) (V L) < 1 / (2 - h))
    (hUH : ∀ t ∈ Icc 0 L, U t < 1 / (2 - h)) (hVH : ∀ t ∈ Icc 0 L, V t < 1 / (2 - h))
    (hgap : 2 * max (U 0) (V L) ≤ L) :
    (∀ t ∈ Icc (max (U 0) (V L)) (L - max (U 0) (V L)), U t = 0 ∧ V t = 0) ∧
      (∀ t ∈ Icc 0 (L / 2), V t ≤ h * max (U 0) (V L) / 2) ∧
      (∀ t ∈ Icc (L / 2) L, U t ≤ h * max (U 0) (V L) / 2) := by
  set H := 1 / (2 - h) with hH
  set a := max (U 0) (V L) with hadef
  have h2 : 0 < 2 - h := by linarith
  have hHH : 1 + h * H = 2 * H := by rw [hH]; field_simp; ring
  have hU0' : 0 ≤ U 0 := hU0 0 ⟨le_rfl, hL.le⟩
  have ha0 : 0 ≤ a := hU0'.trans (le_max_left _ _)
  have hL0 : 0 ≤ L := hL.le
  have hpr : (0 : ℝ) ≤ L := hL0
  have hcmp := linear_compare (s := 1) (a := a) hpr one_pos hh0.le hHH hU hV
    (fun t ht => ⟨hU0 t ht, hUH t ht⟩) (fun t ht => ⟨hV0 t ht, hVH t ht⟩) ha0 ha
    (le_max_left _ _) (le_max_right _ _) (by linarith)
    (by filter_upwards [hdU] with t h1 ht hpos; rw [one_mul]; exact h1 ht hpos)
    (by filter_upwards [hdV] with t h1 ht hpos; rw [one_mul]; exact h1 ht hpos)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have htI : t ∈ Icc 0 L := ⟨ha0.trans ht.1, ht.2.trans (by linarith)⟩
    obtain ⟨h1, h2'⟩ := hcmp t htI
    rw [rampL_eq_zero one_pos (by linarith [ht.1]), rampR_eq_zero one_pos (by linarith [ht.2])]
      at h1 h2'
    simp only [mul_zero, add_zero] at h1 h2'
    exact ⟨le_antisymm h1 (hU0 t htI), le_antisymm h2' (hV0 t htI)⟩
  · have htI : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans (by linarith)⟩
    obtain ⟨-, h2'⟩ := hcmp t htI
    rw [rampR_eq_zero one_pos (by linarith [ht.2]), add_zero] at h2'
    have := rampL_le one_pos ha0 ht.1 (a := a)
    nlinarith
  · have htI : t ∈ Icc 0 L := ⟨(by linarith : (0 : ℝ) ≤ L / 2).trans ht.1, ht.2⟩
    obtain ⟨h1, -⟩ := hcmp t htI
    rw [rampL_eq_zero one_pos (by linarith [ht.1]), zero_add] at h1
    have := rampR_le one_pos ha0 ht.2 (a := a)
    nlinarith

end AngledSofa.Obtuse.PatternI.Ch20L2083
