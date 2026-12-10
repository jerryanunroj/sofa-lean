import SofaProof.Obtuse.PatternI.C2076Prop2052
import SofaProof.Obtuse.PatternI.C2076Area2052Calc

/-!
# The area estimate in the proof of Proposition 20.5.2

`Area2052` (`C2076Prop2052.lean`): for `π/2 < θ < π`, a grounded cap `K` with
`ℓ_bot ≤ w = 1/s` has `A(K) ≤ Q(C)`, `C = cos(θ/2)`.

## Proof (as printed)

Write `S = sin(θ/2)`, so `u_α(θ/2) = (S, C)` and `u_β(θ/2) = (−S, C)`, and put `d = 1/S`,
`b_θ = 2C/S`, `η = −2 cot θ`. Let `a`, `b` be the support values at time `θ/2`.

* The span of the walls at time `θ/2` is `v = (a + b)/S`. By Lemma 20.5.1 the right foot
  satisfies `a/S ≤ V_{R,1} + w` (since `cot(θ/2) − cot θ = 1/s`), and the reflected inequality
  for the left foot gives `v ≤ ℓ_bot + 2w ≤ 3w`.
* At height `y ∈ [0, 1]` the walls are at `L_w(y) = (Cy − b)/S` and `R_w(y) = (a − Cy)/S`, with
  separation `H = v − b_θ y`. The slice of `K` lies in `[L_w, R_w]` and in the interval of
  Lemma 20.5.1 of length at most `J = w + ηy`. Points of `K ∖ N` avoid the wedge `W(θ/2) ⊆ N`,
  so they lie within `d` of one of the walls. Hence the slice length is at most
  `min{2d, H} − min{d, (H − J)⁺}` (`A2052.volume_le_slice`).
* By (20.7), `H − J = v − w − 2wy`. Integrating over `y` (Cavalieri) and using
  `A2052.integral_le` eliminates `v` and gives `A(K) ≤ 2d − C(3d/2 − w + b_θ(1 − C/2)) = Q(C)`.

## Main statements

* `area2052 : Area2052`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse P2052
open scoped RealInnerProductSpace ENNReal

namespace A2052

theorem inner_al_half (θ : ℝ) (p : ℝ²) :
    ⟪p, u (al θ (θ / 2))⟫ = p 0 * sin (θ / 2) + p 1 * cos (θ / 2) := by
  rw [inner_u_decomp, al, show θ / 2 + (π / 2 - θ) = π / 2 - θ / 2 by ring,
    cos_pi_div_two_sub, sin_pi_div_two_sub]

theorem inner_be_half (θ : ℝ) (p : ℝ²) :
    ⟪p, u (be (θ / 2))⟫ = -(p 0 * sin (θ / 2)) + p 1 * cos (θ / 2) := by
  rw [inner_u_decomp, be, cos_add_pi_div_two, sin_add_pi_div_two]; ring

theorem pt_eta (p : ℝ²) : (!₂[p 0, p 1] : ℝ²) = p := by
  ext i; fin_cases i <;> simp

theorem ptA_one (x y : ℝ) : (!₂[x, y] : ℝ²) 1 = y := by simp

theorem ptA_zero (x y : ℝ) : (!₂[x, y] : ℝ²) 0 = x := by simp

end A2052

open A2052 in
/-- **The area estimate** in the proof of Proposition 20.5.2. -/
theorem area2052 : Area2052 := by
  intro θ h0 h1 K hK hg hfl
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) h1
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  set S := sin (θ / 2) with hSdef
  set C := cos (θ / 2) with hCdef
  have hS : 0 < S := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 < C := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hC1 : C ≤ 1 := cos_le_one _
  have hsin : sin θ = 2 * S * C := by
    rw [hSdef, hCdef, ← sin_two_mul]; ring_nf
  have hcos : cos θ = 2 * C ^ 2 - 1 := by
    have := cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [hCdef]; linarith
  set w := 1 / sin θ with hw
  set d := 1 / S with hd
  set a := supportFn K (al θ (θ / 2)) with ha
  set b := supportFn K (be (θ / 2)) with hb
  have hw0 : 0 < w := by positivity
  have hd0 : 0 < d := by positivity
  have hwC : 2 * w * C = d := by
    rw [hw, hd, hsin]; field_simp
  -- `C − S cot θ = S w`
  have hkey : C - S * (cos θ / sin θ) = S * w := by
    rw [hw, hsin, hcos]; field_simp; ring
  have hcs : cos θ / sin θ < 0 := div_neg_of_neg_of_pos hc hs
  -- the slice bounds of Lemma 20.5.1, pointwise
  have hsl : ∀ x y : ℝ, (!₂[x, y] : ℝ²) ∈ K →
      0 ≤ y ∧ y ≤ 1 ∧ floorL K + y * (cos θ / sin θ) ≤ x ∧ x ≤ floorR K - y * (cos θ / sin θ) := by
    intro x y hxy
    have hy := hK.subset hxy
    rw [mem_Hstrip_iff, ptA_one] at hy
    obtain ⟨hR, hL⟩ := slice_bounds h0 h1 hK hg hy
    exact ⟨hy.1, hy.2, hL.trans (sliceL_le hK.isCompact hxy),
      (le_sliceR hK.isCompact hxy).trans hR⟩
  -- the feet of the walls at time `θ/2`
  have hfa : a ≤ S * (floorR K + w) := by
    refine (supportFn_le_iff hK.isCompact hK.nonempty _ _).2 fun p hp => ?_
    rw [inner_al_half]
    rw [← pt_eta p] at hp
    obtain ⟨hy0, hy1, -, hx⟩ := hsl _ _ hp
    have : p 0 * S ≤ (floorR K - p 1 * (cos θ / sin θ)) * S :=
      mul_le_mul_of_nonneg_right hx hS.le
    nlinarith [mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ S * w)]
  have hfb : b ≤ S * (w - floorL K) := by
    refine (supportFn_le_iff hK.isCompact hK.nonempty _ _).2 fun p hp => ?_
    rw [inner_be_half]
    rw [← pt_eta p] at hp
    obtain ⟨hy0, hy1, hx, -⟩ := hsl _ _ hp
    have : (floorL K + p 1 * (cos θ / sin θ)) * S ≤ p 0 * S :=
      mul_le_mul_of_nonneg_right hx hS.le
    nlinarith [mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ S * w)]
  -- the top point gives `a + b ≥ 2C`
  have hab : 2 * C ≤ a + b := by
    obtain ⟨x, hx⟩ := sliceX_nonempty hK hg (y := 1) ⟨zero_le_one, le_rfl⟩
    have h1 := le_supportFn hK.isCompact hx (al θ (θ / 2))
    have h2 := le_supportFn hK.isCompact hx (be (θ / 2))
    rw [inner_al_half, ptA_zero, ptA_one] at h1
    rw [inner_be_half, ptA_zero, ptA_one] at h2
    linarith
  set v := (a + b) / S with hv
  have hv3 : v ≤ 3 * w := by
    rw [hv, div_le_iff₀ hS]
    have : floorLen K = floorR K - floorL K := rfl
    nlinarith
  have hv0 : 2 * C / S ≤ v := by
    rw [hv]; exact div_le_div_of_nonneg_right hab hS.le
  -- the bound on the slice length
  set G : ℝ → ℝ := fun y => min (2 * d) (v - 2 * C / S * y) - min d (max (v - w - 2 * w * y) 0)
    with hG
  have hJX : ∀ y : ℝ, (v - 2 * C / S * y) - (w - 2 * (y * (cos θ / sin θ))) =
      v - w - 2 * w * y := by
    intro y
    rw [hw, hsin, hcos]; field_simp; ring
  have hslice : ∀ y, volume {x : ℝ | (!₂[x, y] : ℝ²) ∈ K \ nicheI θ K} ≤
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (G y)) y := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have key := volume_le_slice (T := {x : ℝ | (!₂[x, y] : ℝ²) ∈ K \ nicheI θ K})
        (L := (C * y - b) / S) (R := (a - C * y) / S) (d := d)
        (p := max ((C * y - b) / S) (floorL K + y * (cos θ / sin θ)))
        (q := min ((a - C * y) / S) (floorR K - y * (cos θ / sin θ)))
        (J := w - 2 * (y * (cos θ / sin θ))) (le_max_left _ _) (min_le_left _ _)
        (by
          have := min_le_right ((a - C * y) / S) (floorR K - y * (cos θ / sin θ))
          have := le_max_right ((C * y - b) / S) (floorL K + y * (cos θ / sin θ))
          have : floorLen K = floorR K - floorL K := rfl
          linarith)
        (by
          rintro x ⟨hxK, hxN⟩
          obtain ⟨-, -, hxl, hxr⟩ := hsl x y hxK
          have h1 := le_supportFn hK.isCompact hxK (al θ (θ / 2))
          have h2 := le_supportFn hK.isCompact hxK (be (θ / 2))
          rw [inner_al_half, ptA_zero, ptA_one] at h1
          rw [inner_be_half, ptA_zero, ptA_one] at h2
          have hR : x ≤ (a - C * y) / S := by rw [le_div_iff₀ hS]; linarith
          have hL : (C * y - b) / S ≤ x := by rw [div_le_iff₀ hS]; linarith
          refine ⟨⟨max_le hL hxl, le_min hR hxr⟩, ?_⟩
          have hW : (!₂[x, y] : ℝ²) ∉ wedgeS θ K (θ / 2) := fun hW =>
            hxN (mem_iUnion₂.2 ⟨θ / 2, ⟨by linarith, by linarith⟩, hW⟩)
          have hW' : ¬ (⟪(!₂[x, y] : ℝ²), u (al θ (θ / 2))⟫ < a - 1 ∧
              ⟪(!₂[x, y] : ℝ²), u (be (θ / 2))⟫ < b - 1) := hW
          rw [inner_al_half, inner_be_half, ptA_zero, ptA_one, not_and_or, not_lt,
            not_lt] at hW'
          rcases hW' with hW | hW
          · refine Or.inr ⟨?_, hR⟩
            rw [hd, show (a - C * y) / S - 1 / S = (a - C * y - 1) / S by ring,
              div_le_iff₀ hS]
            linarith
          · refine Or.inl ⟨hL, ?_⟩
            rw [hd, show (C * y - b) / S + 1 / S = (C * y - b + 1) / S by ring,
              le_div_iff₀ hS]
            linarith)
      refine key.trans (le_of_eq ?_)
      have eH : (a - C * y) / S - (C * y - b) / S = v - 2 * C / S * y := by
        rw [hv]; field_simp; ring
      rw [eH, hJX]
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | (!₂[x, y] : ℝ²) ∈ K \ nicheI θ K} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hy ?_
        obtain ⟨h0', h1', -, -⟩ := hsl x y hx.1
        exact ⟨h0', h1'⟩
      rw [this, measure_empty]
  -- `G ≥ 0` on `[0, 1]`
  have hG0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ G y := by
    intro y hy
    have hH : 0 ≤ v - 2 * C / S * y := by
      have : 2 * C / S * y ≤ 2 * C / S :=
        mul_le_of_le_one_right (by positivity) hy.2
      linarith
    have hJ : 0 ≤ w - 2 * (y * (cos θ / sin θ)) := by
      have : y * (cos θ / sin θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.1 hcs.le
      linarith
    have hX := hJX y
    simp only [hG, min_def, max_def]
    split_ifs <;> linarith
  have hGc : Continuous G := by fun_prop
  -- Cavalieri
  have hmeas : MeasurableSet (K \ nicheI θ K) :=
    hK.isCompact.isClosed.measurableSet.diff (isOpen_nicheI θ K).measurableSet
  unfold areaI
  rw [volume_eq_lintegral_horizontal hmeas]
  calc ∫⁻ y, volume {x : ℝ | (!₂[x, y] : ℝ²) ∈ K \ nicheI θ K}
      ≤ ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (G y)) y :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (∫ y in (0 : ℝ)..1, G y) := by
        rw [lintegral_indicator measurableSet_Icc,
          ← ofReal_integral_eq_lintegral_ofReal (hGc.integrableOn_Icc)
            (ae_restrict_of_forall_mem measurableSet_Icc hG0),
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ ≤ ENNReal.ofReal (Qfl θ) := by
        refine ENNReal.ofReal_le_ofReal ((integral_le hd0.le hw0.le hC.le hC1 hwC hv3).trans
          (le_of_eq ?_))
        have hsq : √(1 - C ^ 2) = S := by
          rw [hCdef, ← sin_sq, Real.sqrt_sq hS.le]
        unfold Qfl
        rw [← hCdef, hsq, hw, hd, hsin]
        have hsc : S ^ 2 + C ^ 2 = 1 := by rw [hSdef, hCdef]; exact sin_sq_add_cos_sq _
        field_simp
        linear_combination (2 * C ^ 2 - 2 * C - 5) * hsc

end AngledSofa.Obtuse.PatternI.C2076
