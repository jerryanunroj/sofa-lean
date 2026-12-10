import SofaProof.Acute.PolyMax

/-!
# Lemma 6.3.2 (bounded width)

Lemma 6.3.2 as printed: let `ω = θ` and `θ/2 ∈ Θ`. If `K ∈ K_Θ` has `A_Θ(K) ≥ 0`, then its
`x`-width `d` satisfies `d ≤ D₀(θ)`, where `D₀` is the larger root of
`d = (d − 2 csc(θ/2))² / (4 cot(θ/2))`.

* `D0` is the explicit larger root `2(c + k) + 2√(k² + 2ck)` (`c = csc(θ/2)`, `k = cot(θ/2)`);
  `D0_isRoot`, `le_D0_of_isRoot` and `D0_isGreatest` show it is the larger root.
* `lemma632` is the lemma. The `x`-width of the cap `K` is `h_K(0) + h_K(π)`.

The proof follows the printed one: the cap has area at most `d` (it lies in the unit strip
`0 ≤ y ≤ 1` and has width `d`), and the middle hallway `t = θ/2` cuts a tent of slope
`tan(θ/2)` over a base of length `L ≥ d − 2 csc(θ/2)` out of the niche, of area `tan(θ/2) L²/4`.
So `A_Θ(K) ≥ 0` forces `(d − 2 csc(θ/2))² ≤ 4 cot(θ/2) d`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- `D₀(θ)` (Lemma 6.3.2): the larger root of `d = (d − 2 csc(θ/2))² / (4 cot(θ/2))`, namely
`2(c + k) + 2√(k² + 2ck)` with `c = csc(θ/2)`, `k = cot(θ/2)` (`D0_isRoot`, `le_D0_of_isRoot`). -/
def D0 (θ : ℝ) : ℝ :=
  2 * (1 / sin (θ / 2) + cos (θ / 2) / sin (θ / 2)) +
    2 * √((cos (θ / 2) / sin (θ / 2)) ^ 2 + 2 * (1 / sin (θ / 2)) * (cos (θ / 2) / sin (θ / 2)))

/-- The quadratic behind `D₀`: for `c, k > 0`, if `(d − 2c)² ≤ 4kd` then
`d ≤ 2(c + k) + 2√(k² + 2ck)`. -/
theorem l632_le_root {c k d : ℝ} (h : (d - 2 * c) ^ 2 ≤ 4 * k * d) :
    d ≤ 2 * (c + k) + 2 * √(k ^ 2 + 2 * c * k) := by
  have hr := Real.sqrt_nonneg (k ^ 2 + 2 * c * k)
  have hsq : (d - 2 * (c + k)) ^ 2 ≤ (2 * √(k ^ 2 + 2 * c * k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [h, sq_nonneg (d - 2 * c), sq_nonneg (d - 2 * (c + k))])]
    nlinarith
  have := abs_le_of_sq_le_sq' hsq (by positivity)
  linarith [this.2]

theorem l632_sincos_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    0 < sin (θ / 2) ∧ 0 < cos (θ / 2) :=
  ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

/-- `D₀(θ)` is a root of `d = (d − 2 csc(θ/2))² / (4 cot(θ/2))`. -/
theorem D0_isRoot {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    D0 θ = (D0 θ - 2 * (1 / sin (θ / 2))) ^ 2 / (4 * (cos (θ / 2) / sin (θ / 2))) := by
  obtain ⟨hs, hc⟩ := l632_sincos_pos hθ0 hθ1
  set c := 1 / sin (θ / 2)
  set k := cos (θ / 2) / sin (θ / 2)
  have hk : 0 < k := div_pos hc hs
  have hc0 : 0 < c := by positivity
  set r := √(k ^ 2 + 2 * c * k) with hr
  have hr2 : r ^ 2 = k ^ 2 + 2 * c * k := Real.sq_sqrt (by positivity)
  have hD : D0 θ = 2 * (c + k) + 2 * r := by
    simp only [D0, c, k, r]
  rw [hD, eq_div_iff (by positivity)]
  nlinarith [hr2]

/-- Every root of `d = (d − 2 csc(θ/2))² / (4 cot(θ/2))` is at most `D₀(θ)`: `D₀` is the larger
root. -/
theorem le_D0_of_isRoot {θ d : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    (hd : d = (d - 2 * (1 / sin (θ / 2))) ^ 2 / (4 * (cos (θ / 2) / sin (θ / 2)))) : d ≤ D0 θ := by
  obtain ⟨hs, hc⟩ := l632_sincos_pos hθ0 hθ1
  have hk : 0 < cos (θ / 2) / sin (θ / 2) := div_pos hc hs
  have h : (d - 2 * (1 / sin (θ / 2))) ^ 2 ≤ 4 * (cos (θ / 2) / sin (θ / 2)) * d := by
    rw [eq_div_iff (by positivity)] at hd
    linarith
  have := l632_le_root h
  simp only [D0]
  convert this using 3

/-- The area under a tent of slope `τ` on `[p, q]`. -/
theorem l632_integral_tent (τ p q : ℝ) (hpq : p ≤ q) :
    ∫ x in p..q, τ * min (x - p) (q - x) = τ * (q - p) ^ 2 / 4 := by
  set m := (p + q) / 2
  have hc : Continuous fun x : ℝ => τ * min (x - p) (q - x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in p..m, τ * min (x - p) (q - x) = ∫ x in p..m, τ * (x - p) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by simp only [m]; linarith)] at hx
    rw [min_eq_left (by simp only [m] at hx; linarith [hx.2])]
  have e2 : ∫ x in m..q, τ * min (x - p) (q - x) = ∫ x in m..q, τ * (q - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by simp only [m]; linarith)] at hx
    rw [min_eq_right (by simp only [m] at hx; linarith [hx.1])]
  rw [e1, e2, intervalIntegral.integral_comp_sub_right (fun x => τ * x),
    intervalIntegral.integral_comp_sub_left (fun x => τ * x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_id]
  simp only [m]
  ring

/-- `D₀(θ)` is the larger root: it is the greatest solution of
`d = (d − 2 csc(θ/2))² / (4 cot(θ/2))`. -/
theorem D0_isGreatest {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    IsGreatest {d : ℝ | d = (d - 2 * (1 / sin (θ / 2))) ^ 2 / (4 * (cos (θ / 2) / sin (θ / 2)))}
      (D0 θ) :=
  ⟨D0_isRoot hθ0 hθ1, fun _ hd => le_D0_of_isRoot hθ0 hθ1 hd⟩

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-- **Lemma 6.3.2** (Bounded width), as printed. Let `ω = θ` and `θ/2 ∈ Θ`. If `K ∈ K_Θ` has
`A_Θ(K) ≥ 0`, then its `x`-width `d = h_K(0) + h_K(π)` satisfies `d ≤ D₀(θ)`. -/
theorem lemma632 (hP : PolySetupθ θ ω Θ) (hωθ : ω = θ) (hmid : θ / 2 ∈ Θ) {K : Set ℝ²}
    (hK : IsPolyCapθ θ ω Θ K) (hA : 0 ≤ polyAreaθ θ ω Θ K) :
    supportFn K 0 + supportFn K π ≤ D0 θ := by
  have hθ0 := hP.setup.θ_pos
  have hθ1 : θ < π := by linarith [hP.setup.θ_le, pi_pos]
  obtain ⟨hS, hC⟩ := l632_sincos_pos hθ0 hθ1
  set S := sin (θ / 2)
  set C := cos (θ / 2)
  set h := supportFn K with hh
  set a := al θ (θ / 2) with ha
  set b := be (θ / 2) with hb
  have hsa : sin a = C := by rw [ha, sin_al_eq, show θ - θ / 2 = θ / 2 by ring]
  have hca : cos a = S := by rw [ha, cos_al_eq, show θ - θ / 2 = θ / 2 by ring]
  have hsb : sin b = C := by rw [hb, sin_be_eq]
  have hcb : cos b = -S := by rw [hb, cos_be_eq]
  set d := h 0 + h π with hd
  set xW := (h a - 1) / S with hxW
  set xZ := -((h b - 1) / S) with hxZ
  set L := xW - xZ with hL
  set τ := S / C with hτ
  have hτ0 : 0 < τ := div_pos hS hC
  -- the width is at most `L + 2 csc(θ/2)`
  have hA0 : h 0 ≤ h a / S := by
    rw [hh, supportFn_le_iff hK.1.isCompact hK.1.nonempty]
    intro p hp
    have h1 := hK.1.inner_le hp a
    have h2 : (0 : ℝ) ≤ p 1 := (hK.1.subset_fanθ hp).1
    rw [inner_u_decomp, hca, hsa] at h1
    rw [inner_u_zero, le_div_iff₀ hS]
    nlinarith [mul_nonneg h2 hC.le]
  have hAπ : h π ≤ h b / S := by
    rw [hh, supportFn_le_iff hK.1.isCompact hK.1.nonempty]
    intro p hp
    have h1 := hK.1.inner_le hp b
    have h2 : (0 : ℝ) ≤ p 1 := (hK.1.subset_fanθ hp).1
    rw [inner_u_decomp, hcb, hsb] at h1
    rw [inner_u_pi, le_div_iff₀ hS]
    nlinarith [mul_nonneg h2 hC.le]
  have hdL : d ≤ L + 2 * (1 / S) := by
    have e : L + 2 * (1 / S) = h a / S + h b / S := by
      rw [hL, hxW, hxZ]; field_simp; ring
    rw [e, hd]
    linarith
  -- the cap has area at most `d`
  have hfloor : ∀ x, floorFθ θ ω h x = 0 := fun x => by
    refine floorF_eq_zeroθ hωθ ?_ x
    rw [hh]
    exact hK.1.supp_top
  have hcapvol : volume.real (capHθ θ ω Θ h) ≤ d := by
    rw [measureReal_capHθ hP]
    have hzero : ∀ x ∉ posUθ θ ω Θ h, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 = 0 := by
      intro x hx
      have : roofUθ θ ω Θ h x ≤ floorFθ θ ω h x := not_lt.1 hx
      exact max_eq_right (by linarith)
    have hres : ∫ x, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 =
        ∫ x in posUθ θ ω Θ h, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    have hbd : ∀ x ∈ posUθ θ ω Θ h, ‖max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0‖ ≤ 1 := by
      intro x _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hfloor, sub_zero]
      refine max_le ?_ zero_le_one
      refine le_trans (Finset.inf'_le _ (mem_diamondθFin_of_fan (pi_div_two_mem_fanθFin θ ω))) ?_
      rw [lineFn, cos_pi_div_two, sin_pi_div_two, mul_zero, sub_zero, div_one, hh]
      exact le_of_eq hK.1.supp_top
    have hfin : volume (posUθ θ ω Θ h) < ⊤ := lt_top_iff_ne_top.2 (volume_posU_ne_topθ hP h)
    have hle := norm_setIntegral_le_of_norm_le_const (C := 1) hfin hbd
    rw [Real.norm_eq_abs] at hle
    rw [hres]
    refine le_trans (le_abs_self _) (le_trans hle ?_)
    have hR : cornerR θ K 0 ≤ h 0 := by
      have := le_supportFn hK.1.isCompact (hK.1.cornerR_mem hP.setup) 0
      rwa [inner_u_zero] at this
    have hL' : -cornerL θ ω K 0 ≤ h π := by
      have := le_supportFn hK.1.isCompact (hK.1.cornerL_mem hP.setup) π
      rwa [inner_u_pi] at this
    rw [posU_eq_Iooθ hP hK, Real.volume_real_Ioo, one_mul, hd]
    have hdnn : 0 ≤ h 0 + h π := by
      obtain ⟨p, hp⟩ := hK.1.nonempty
      have h1 := le_supportFn hK.1.isCompact hp 0
      have h2 := le_supportFn hK.1.isCompact hp π
      rw [inner_u_zero] at h1
      rw [inner_u_pi] at h2
      linarith
    exact max_le (by linarith) hdnn
  -- the middle wedge cuts out a triangle of area `τ L² / 4`
  have hnichevol : 0 < L → τ * L ^ 2 / 4 ≤ volume.real (nicheHθ θ ω Θ hP.nonempty h) := by
    intro hL0
    have hlow : ∀ x ∈ Icc xZ xW,
        τ * min (x - xZ) (xW - x) ≤ max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 := by
      rintro x ⟨hx1, hx2⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [hfloor, sub_zero]
      refine le_trans ?_ (Finset.le_sup' (fun t => min (lineFn (al θ t) (h (al θ t) - 1) x)
        (lineFn (be t) (h (be t) - 1) x)) hmid)
      have e1 : lineFn a (h a - 1) x = τ * (xW - x) := by
        rw [lineFn, hxW, hca, hsa, hτ]
        field_simp
      have e2 : lineFn b (h b - 1) x = τ * (x - xZ) := by
        rw [lineFn, hxZ, hcb, hsb, hτ]
        field_simp
        ring
      rw [← ha, ← hb, e1, e2, ← mul_min_of_nonneg _ _ hτ0.le, min_comm]
    have hintR := integrable_posPart_Rθ hP h
    have hcg : Continuous fun x : ℝ => τ * min (x - xZ) (xW - x) := by fun_prop
    have h1 : (∫ x in Icc xZ xW, τ * min (x - xZ) (xW - x)) ≤
        ∫ x in Icc xZ xW, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 :=
      setIntegral_mono_on (hcg.integrableOn_Icc) hintR.integrableOn measurableSet_Icc hlow
    have h2 : (∫ x in Icc xZ xW, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0) ≤
        ∫ x, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 :=
      setIntegral_le_integral hintR (Eventually.of_forall fun x => le_max_right _ _)
    have h3 : (∫ x in Icc xZ xW, τ * min (x - xZ) (xW - x)) = τ * L ^ 2 / 4 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        l632_integral_tent τ xZ xW (by linarith)]
    rw [measureReal_nicheHθ hP]
    rw [← h3]
    exact h1.trans h2
  -- combine
  have harea : volume.real (nicheHθ θ ω Θ hP.nonempty h) ≤ volume.real (capHθ θ ω Θ h) := by
    have := hA
    rw [polyAreaθ_eq_areaHθ hP hK.1, ← hh, areaH_eqθ hP] at this
    linarith
  have hk : 0 < C / S := div_pos hC hS
  have hD0 : D0 θ = 2 * (1 / S + C / S) + 2 * √((C / S) ^ 2 + 2 * (1 / S) * (C / S)) := rfl
  rcases le_or_gt d (2 * (1 / S)) with hcase | hcase
  · refine hcase.trans ?_
    rw [hD0]
    have := Real.sqrt_nonneg ((C / S) ^ 2 + 2 * (1 / S) * (C / S))
    have : 0 ≤ C / S := hk.le
    linarith
  · have hL0 : 0 < L := by linarith
    have hkey := hnichevol hL0
    have hdle : τ * L ^ 2 / 4 ≤ d := le_trans hkey (le_trans harea hcapvol)
    have hLd : d - 2 * (1 / S) ≤ L := by linarith
    have hsq : (d - 2 * (1 / S)) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by linarith) hLd 2
    have hq : (d - 2 * (1 / S)) ^ 2 ≤ 4 * (C / S) * d := by
      have e : τ * (C / S) = 1 := by rw [hτ]; field_simp
      have : τ * (d - 2 * (1 / S)) ^ 2 ≤ 4 * d := by nlinarith
      nlinarith [hk]
    have := l632_le_root (c := 1 / S) (k := C / S) hq
    rw [hD0]
    convert this using 3

end AngledSofa.Paper
