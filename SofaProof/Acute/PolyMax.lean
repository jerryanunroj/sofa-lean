import SofaProof.Acute.PolyBalance
import Sofa.PolyMax

/-!
# Existence of maximum polygon caps (Lemma 6.2.3, Lemma 6.3.2, Theorem 6.3.3)

The port of sofa-formal's `Sofa/PolyMax.lean` (Baek's Lemma 3.4.2 and Theorem 3.4.3) to the
angled hallway.

* `tendsto_areaH_of_tendstoθ`: `A_Θ(h)` depends continuously on the support values
  (Lemma 6.2.3).
* `topC_mem`: for `ω < θ` every ω-cap contains the top corner `C = (tan(ε/2), 1)` of `P`.
* `subset_ball_of_ltθ`: for `ω < θ` the parallelogram `P` is bounded, so every cap is.
* `width_le_of_area_nonnegθ`: **Lemma 6.3.2** for `ω = θ`: a polygon cap with `A_Θ ≥ 0` has
  bounded width, in terms of one angle `t₁ ∈ Θ` alone.
* `exists_isMaxPolyCapθ`: **Theorem 6.3.3**, a maximum polygon cap exists.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Acute

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-! ## Continuity of `A_Θ` in the support values -/

section Continuity

variable (hP : PolySetupθ θ ω Θ)
include hP

/-- The sup of `1 / sin s` over `Θ^⋄`. -/
def invSinSupθ (θ ω : ℝ) (Θ : Finset ℝ) : ℝ :=
  (diamondθFin θ ω Θ).sup' (diamondθFin_nonempty θ ω Θ) fun s => (sin s)⁻¹

omit hP in
lemma invSin_leθ {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ) : (sin s)⁻¹ ≤ invSinSupθ θ ω Θ :=
  Finset.le_sup' (fun s => (sin s)⁻¹) hs

lemma invSinSup_posθ : 0 < invSinSupθ θ ω Θ := by
  obtain ⟨s, hs⟩ := diamondθFin_nonempty θ ω Θ
  exact lt_of_lt_of_le (inv_pos.2 (hP.sin_pos hs)) (invSin_leθ hs)

/-- Uniform bound for the difference of the three graphs of two support vectors. -/
lemma abs_areaIntegrand_sub_leθ {h h' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ s ∈ diamondθFin θ ω Θ, |h' s - h s| ≤ c) (x : ℝ) :
    |areaIntegrandθ θ ω Θ hP.nonempty h' x - areaIntegrandθ θ ω Θ hP.nonempty h x| ≤
      4 * (c * invSinSupθ θ ω Θ) := by
  set C := c * invSinSupθ θ ω Θ with hC
  have hC0 : 0 ≤ C := mul_nonneg hc (invSinSup_posθ hP).le
  have hline : ∀ s ∈ diamondθFin θ ω Θ, ∀ k : ℝ,
      |lineFn s (h' s - k) x - lineFn s (h s - k) x| ≤ C := by
    intro s hs k
    rw [abs_lineFn_sub_lineFn (hP.sin_pos hs), show h' s - k - (h s - k) = h' s - h s by ring, hC,
      div_eq_mul_inv]
    exact mul_le_mul (hd s hs) (invSin_leθ hs) (inv_pos.2 (hP.sin_pos hs)).le hc
  have hU : |roofUθ θ ω Θ h' x - roofUθ θ ω Θ h x| ≤ C :=
    abs_inf'_sub_inf'_le _ fun s hs => by simpa using hline s hs 0
  have hF : |floorFθ θ ω h' x - floorFθ θ ω h x| ≤ C :=
    abs_sup'_sub_sup'_le _ fun s hs => hline s (mem_diamondθFin_of_fan hs) 1
  have hR : |roofRθ θ Θ hP.nonempty h' x - roofRθ θ Θ hP.nonempty h x| ≤ C :=
    abs_sup'_sub_sup'_le _ fun t ht =>
      (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hline _ (al_mem_diamondθFin ht) 1)
        (hline _ (be_mem_diamondθFin ht) 1))
  have h1 := abs_max_sub_max_le_abs (roofUθ θ ω Θ h' x - floorFθ θ ω h' x)
    (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0
  have h2 := abs_max_sub_max_le_abs (roofRθ θ Θ hP.nonempty h' x - floorFθ θ ω h' x)
    (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0
  have e1 : |roofUθ θ ω Θ h' x - floorFθ θ ω h' x - (roofUθ θ ω Θ h x - floorFθ θ ω h x)| ≤ 2 * C := by
    rw [show roofUθ θ ω Θ h' x - floorFθ θ ω h' x - (roofUθ θ ω Θ h x - floorFθ θ ω h x) =
      (roofUθ θ ω Θ h' x - roofUθ θ ω Θ h x) - (floorFθ θ ω h' x - floorFθ θ ω h x) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have e2 : |roofRθ θ Θ hP.nonempty h' x - floorFθ θ ω h' x -
      (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x)| ≤ 2 * C := by
    rw [show roofRθ θ Θ hP.nonempty h' x - floorFθ θ ω h' x -
      (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) =
      (roofRθ θ Θ hP.nonempty h' x - roofRθ θ Θ hP.nonempty h x) -
      (floorFθ θ ω h' x - floorFθ θ ω h x) by ring]
    exact (abs_sub _ _).trans (by linarith)
  unfold areaIntegrandθ
  set A := max (roofUθ θ ω Θ h' x - floorFθ θ ω h' x) 0
  set A' := max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0
  set B := max (roofRθ θ Θ hP.nonempty h' x - floorFθ θ ω h' x) 0
  set B' := max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0
  rw [show A - B - (A' - B') = (A - A') - (B - B') by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- `A_Θ` is continuous in the support values (uniformly on a fixed window). -/
theorem tendsto_areaH_of_tendstoθ {hs : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {c : ℕ → ℝ}
    (hc0 : ∀ n, 0 ≤ c n)
    (hev : ∀ᶠ n in atTop, (∀ s ∈ diamondθFin θ ω Θ, |hs n s - h s| ≤ c n) ∧ c n ≤ 1)
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => areaHθ θ ω Θ hP.nonempty (hs n)) atTop (𝓝 (areaHθ θ ω Θ hP.nonempty h)) := by
  obtain ⟨M, hM0, hM⟩ := exists_windowθ hP h
  have hintg : ∀ n, Integrable (areaIntegrandθ θ ω Θ hP.nonempty (hs n)) := fun n =>
    (integrable_posPart_Uθ hP (hs n)).sub (integrable_posPart_Rθ hP (hs n))
  have hinth : Integrable (areaIntegrandθ θ ω Θ hP.nonempty h) :=
    (integrable_posPart_Uθ hP h).sub (integrable_posPart_Rθ hP h)
  have hsupph : ∀ x, M ≤ |x| → areaIntegrandθ θ ω Θ hP.nonempty h x = 0 := by
    intro x hx
    have := hM h (fun s _ => by simp) x hx
    exact areaIntegrand_eq_zeroθ hP this.1 this.2
  have hbound : ∀ᶠ n in atTop, |areaHθ θ ω Θ hP.nonempty (hs n) - areaHθ θ ω Θ hP.nonempty h| ≤
      2 * M * (4 * (c n * invSinSupθ θ ω Θ)) := by
    filter_upwards [hev] with n hn
    obtain ⟨hcle, hc1⟩ := hn
    have hsupp : ∀ x, M ≤ |x| → areaIntegrandθ θ ω Θ hP.nonempty (hs n) x = 0 := by
      intro x hx
      have := hM (hs n) (fun s hsm => (hcle s hsm).trans hc1) x hx
      exact areaIntegrand_eq_zeroθ hP this.1 this.2
    have hdiff : areaHθ θ ω Θ hP.nonempty (hs n) - areaHθ θ ω Θ hP.nonempty h =
        ∫ x, (areaIntegrandθ θ ω Θ hP.nonempty (hs n) x - areaIntegrandθ θ ω Θ hP.nonempty h x) := by
      rw [areaHθ, areaHθ, ← integral_sub (hintg n) hinth]
    have hzero : ∀ x ∉ Icc (-M) M,
        areaIntegrandθ θ ω Θ hP.nonempty (hs n) x - areaIntegrandθ θ ω Θ hP.nonempty h x = 0 := by
      intro x hx
      have hx' : M ≤ |x| := by
        by_contra hlt
        exact hx (abs_le.1 (not_le.1 hlt).le)
      rw [hsupp x hx', hsupph x hx', sub_zero]
    have hrestrict : ∫ x, (areaIntegrandθ θ ω Θ hP.nonempty (hs n) x -
        areaIntegrandθ θ ω Θ hP.nonempty h x) =
        ∫ x in Icc (-M) M, (areaIntegrandθ θ ω Θ hP.nonempty (hs n) x -
          areaIntegrandθ θ ω Θ hP.nonempty h x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    rw [hdiff, hrestrict]
    have hle := norm_setIntegral_le_of_norm_le_const (C := 4 * (c n * invSinSupθ θ ω Θ))
      (s := Icc (-M) M) (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top)
      (fun x _ => by
        rw [Real.norm_eq_abs]
        exact abs_areaIntegrand_sub_leθ hP (hc0 n) (fun s hsm => hcle s hsm) x)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    rw [Real.volume_real_Icc, max_eq_left (by linarith : (0:ℝ) ≤ M - -M)]
    have : 0 ≤ 4 * (c n * invSinSupθ θ ω Θ) :=
      mul_nonneg (by norm_num) (mul_nonneg (hc0 n) (invSinSup_posθ hP).le)
    nlinarith
  have hlim : Tendsto (fun n => 2 * M * (4 * (c n * invSinSupθ θ ω Θ))) atTop (𝓝 0) := by
    have : Tendsto (fun n => 2 * M * (4 * (c n * invSinSupθ θ ω Θ))) atTop
        (𝓝 (2 * M * (4 * (0 * invSinSupθ θ ω Θ)))) :=
      ((hc.mul_const (invSinSupθ θ ω Θ)).const_mul 4).const_mul (2 * M)
    simpa using this
  have hzero : Tendsto
      (fun n => areaHθ θ ω Θ hP.nonempty (hs n) - areaHθ θ ω Θ hP.nonempty h) atTop (𝓝 0) :=
    squeeze_zero_norm' (hbound.mono fun n hn => by rw [Real.norm_eq_abs]; exact hn) hlim
  exact tendsto_sub_nhds_zero_iff.1 hzero

end Continuity

/-! ## For `ω < θ` every cap contains `C` -/

section TopC

variable {K : Set ℝ²}

theorem topC_zero (θ ω : ℝ) : topC θ ω 0 = tan ((θ - ω) / 2) := by simp [topC]

theorem topC_one (θ ω : ℝ) : topC θ ω 1 = 1 := by simp [topC]

/-- For `ω < θ` every ω-cap contains the top corner `C = (tan(ε/2), 1)` of `P` (the analogue of
Baek's Remark 3.4.1). -/
theorem topC_mem (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) : topC θ ω ∈ K := by
  have hsε : 0 < sin (θ - ω) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hcε := hs.cos_ε_pos
  have hC1 := inner_topC_u_al hs
  rw [inner_u_al, topC_zero, topC_one, one_mul] at hC1
  -- the contact points with the two upper lines
  obtain ⟨p, hpK, hp⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ ω)
  obtain ⟨q, hqK, hq⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (π / 2)
  rw [hK.supp_end, inner_u_al] at hp
  rw [hK.supp_top, inner_u_pi_div_two] at hq
  have hp1 : p 1 ≤ 1 := (hK.subset_Pθ hpK).1.2
  have hqω : ⟪q, u (al θ ω)⟫ ≤ 1 := (hK.subset_Pθ hqK).2.2
  rw [inner_u_al, hq, one_mul] at hqω
  refine hK.mem_of_fan_of_J ⟨by rw [topC_one]; norm_num, (inner_topC_u_al hs).symm ▸ zero_le_one⟩
    fun φ hφ => ?_
  rcases hφ with ⟨s, ⟨hs0, hsω⟩, rfl⟩ | ⟨s, ⟨hs0, hsω⟩, rfl⟩
  · -- `φ = α(s)`: compare with `p`
    refine le_trans ?_ (hK.inner_le hpK (al θ s))
    rw [inner_u_al, inner_u_al, topC_zero, topC_one]
    have hsin : 0 ≤ sin (ω - s) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.ω_le_pi_div_two, pi_pos])
    have e : sin (ω - s) = sin (θ - s) * cos (θ - ω) - cos (θ - s) * sin (θ - ω) := by
      rw [← sin_sub]; ring_nf
    -- `sin ε · ⟪p − C, u_{α(s)}⟫ = (1 − p₁) sin(ω − s)`
    have key : sin (θ - ω) * ((p 0 - tan ((θ - ω) / 2)) * sin (θ - s) + (p 1 - 1) * cos (θ - s)) =
        (1 - p 1) * sin (ω - s) := by
      rw [e]
      have h0 : (p 0 - tan ((θ - ω) / 2)) * sin (θ - ω) = (1 - p 1) * cos (θ - ω) := by linarith
      linear_combination sin (θ - s) * h0
    have : 0 ≤ (p 0 - tan ((θ - ω) / 2)) * sin (θ - s) + (p 1 - 1) * cos (θ - s) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p 1) hsin
      rw [← key] at this
      exact (mul_nonneg_iff_of_pos_left hsε).1 this
    nlinarith
  · -- `φ = β(s)`: compare with `q`
    refine le_trans ?_ (hK.inner_le hqK (be s))
    rw [inner_u_be, inner_u_be, topC_zero, topC_one, hq]
    have hq0 : q 0 ≤ tan ((θ - ω) / 2) := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hsε]
    have hss : 0 ≤ sin s :=
      sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [hs.ω_le_pi_div_two, pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right hq0 hss]

end TopC

/-! ## Lemma 6.3.2: caps with nonnegative area are uniformly bounded -/

section Bound2

/-- For `ω < θ` the parallelogram `P` is bounded, hence so is every cap. -/
lemma subset_ball_of_ltθ (hs : Setup θ ω) {K : Set ℝ²} (hK : IsCapθ θ ω K) (hlt : ω < θ) :
    K ⊆ Metric.closedBall (0 : ℝ²) ((sin (θ - ω))⁻¹ + 1) := by
  have hsε : 0 < sin (θ - ω) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hcε := hs.cos_ε_pos
  intro p hp
  rw [mem_closedBall_zero_iff]
  obtain ⟨⟨hy0, hy1⟩, hu0, hu1⟩ := hK.subset_Pθ hp
  rw [inner_u_al] at hu0 hu1
  refine norm_le_add_of_abs_coord_le ?_ (abs_le.2 ⟨by linarith, hy1⟩)
  have h1 : p 0 ≤ 1 / sin (θ - ω) := by
    rw [le_div_iff₀ hsε]
    nlinarith [mul_nonneg hy0 hcε.le]
  have h2 : -(1 / sin (θ - ω)) ≤ p 0 := by
    rw [← neg_div, div_le_iff₀ hsε]
    nlinarith [mul_le_mul_of_nonneg_right hy1 hcε.le, cos_le_one (θ - ω)]
  rw [inv_eq_one_div, abs_le]
  exact ⟨h2, h1⟩

/-- For `ω = θ` the two fan normals are both `π/2`, and the fan floor is the `x`-axis. -/
lemma floorF_eq_zeroθ {h : ℝ → ℝ} (hωθ : ω = θ) (h2 : h (π / 2) = 1) (x : ℝ) :
    floorFθ θ ω h x = 0 := by
  have hal : al θ ω = π / 2 := by rw [hωθ]; simp only [al]; ring
  have hval : ∀ s ∈ fanθFin θ ω, lineFn s (h s - 1) x = 0 := by
    intro s hs
    have hs2 : s = π / 2 := by
      rcases mem_fanθFin.1 hs with hs' | hs'
      · rw [hs', hal]
      · exact hs'
    rw [hs2, h2, sub_self, lineFn, cos_pi_div_two, sin_pi_div_two]
    ring
  refine le_antisymm ((Finset.sup'_le_iff _ _).2 fun s hs => (hval s hs).le) ?_
  rw [← hval _ (pi_div_two_mem_fanθFin θ ω)]
  exact Finset.le_sup' (fun s => lineFn s (h s - 1) x) (pi_div_two_mem_fanθFin θ ω)

variable (hP : PolySetupθ θ ω Θ)
include hP

/-- **Lemma 6.3.2** (Baek's Lemma 3.4.2), for `ω = θ`: a polygon cap with `A_Θ ≥ 0` has
bounded width, in terms of one angle `t₁ ∈ Θ` alone. The bound uses the wedge of `t₁`, whose
walls have normals `α(t₁)` and `β(t₁)`. -/
theorem width_le_of_area_nonnegθ (hωθ : ω = θ) {t₁ : ℝ} (ht₁ : t₁ ∈ Θ) {K : Set ℝ²}
    (hK : IsPolyCapθ θ ω Θ K) (hA : 0 ≤ polyAreaθ θ ω Θ K) :
    supportFn K 0 + supportFn K π ≤
      max (2 * ((cos (al θ t₁))⁻¹ + (-cos (be t₁))⁻¹))
        (32 / min (cos (al θ t₁) / sin (al θ t₁)) (-cos (be t₁) / sin (be t₁))) := by
  set h := supportFn K with hh
  set a := al θ t₁ with ha
  set b := be t₁ with hb
  have hsa : 0 < sin a := hP.sin_al_pos ht₁
  have hca : 0 < cos a := hP.cos_al_pos ht₁
  have hsb : 0 < sin b := hP.sin_be_pos ht₁
  have hcb : 0 < -cos b := neg_pos.2 (hP.cos_be_neg ht₁)
  set c₁ := (cos a)⁻¹ + (-cos b)⁻¹ with hc₁
  set κ := min (cos a / sin a) (-cos b / sin b) with hκ
  have hκ0 : 0 < κ := lt_min (div_pos hca hsa) (div_pos hcb hsb)
  set d := h 0 + h π with hd
  set xW := (h a - 1) / cos a with hxW
  set xZ := -((h b - 1) / -cos b) with hxZ
  set L := xW - xZ with hL
  -- the width is at most `L + c₁`
  have hA0 : h 0 ≤ h a / cos a := by
    rw [hh, supportFn_le_iff hK.1.isCompact hK.1.nonempty]
    intro p hp
    have h1 := hK.1.inner_le hp a
    have h2 : (0 : ℝ) ≤ p 1 := (hK.1.subset_fanθ hp).1
    rw [inner_u_decomp] at h1
    rw [inner_u_zero, le_div_iff₀ hca]
    nlinarith [mul_nonneg h2 hsa.le]
  have hAπ : h π ≤ h b / -cos b := by
    rw [hh, supportFn_le_iff hK.1.isCompact hK.1.nonempty]
    intro p hp
    have h1 := hK.1.inner_le hp b
    have h2 : (0 : ℝ) ≤ p 1 := (hK.1.subset_fanθ hp).1
    rw [inner_u_decomp] at h1
    rw [inner_u_pi, le_div_iff₀ hcb]
    nlinarith [mul_nonneg h2 hsb.le]
  have hdL : d ≤ L + c₁ := by
    rw [hd, hL, hxW, hxZ, hc₁]
    have e1 : h a / cos a = (h a - 1) / cos a + (cos a)⁻¹ := by
      field_simp
      ring
    have e2 : h b / -cos b = (h b - 1) / -cos b + (-cos b)⁻¹ := by
      field_simp
      ring
    rw [e1] at hA0
    rw [e2] at hAπ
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
    -- `I = (V_L, V_R)` and `V_L, V_R ∈ K`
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
  -- the niche has area at least `κ L² / 8`
  have hnichevol : ∀ hL0 : 0 < L, κ * L ^ 2 / 8 ≤ volume.real (nicheHθ θ ω Θ hP.nonempty h) := by
    intro hL0
    set a' := xZ + L / 4 with ha'
    set b' := xW - L / 4 with hb'
    have hab : b' - a' = L / 2 := by rw [ha', hb', hL]; ring
    set c₀ := κ * (L / 4) with hc₀
    have hlow : ∀ x ∈ Icc a' b',
        c₀ ≤ max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 := by
      rintro x ⟨hx1, hx2⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [hfloor, sub_zero]
      refine le_trans ?_ (Finset.le_sup' (fun t => min (lineFn (al θ t) (h (al θ t) - 1) x)
        (lineFn (be t) (h (be t) - 1) x)) ht₁)
      refine le_min ?_ ?_
      · have e : lineFn a (h a - 1) x = (xW - x) * (cos a / sin a) := by
          rw [lineFn, hxW]
          field_simp
        rw [← ha, e, hc₀]
        have h1 : L / 4 ≤ xW - x := by rw [hb'] at hx2; linarith
        have h2 : κ ≤ cos a / sin a := min_le_left _ _
        nlinarith [hκ0.le, div_pos hca hsa]
      · have e : lineFn b (h b - 1) x = (x - xZ) * (-cos b / sin b) := by
          have hcb' : cos b ≠ 0 := by linarith
          rw [lineFn, hxZ]
          field_simp
          ring
        rw [← hb, e, hc₀]
        have h1 : L / 4 ≤ x - xZ := by rw [ha'] at hx1; linarith
        have h2 : κ ≤ -cos b / sin b := min_le_right _ _
        nlinarith [hκ0.le, div_pos hcb hsb]
    have hintR := integrable_posPart_Rθ hP h
    have h1 : (∫ _x in Icc a' b', c₀) ≤
        ∫ x in Icc a' b', max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 := by
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        hintR.integrableOn measurableSet_Icc hlow
    have h2 : (∫ x in Icc a' b', max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0) ≤
        ∫ x, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0 :=
      setIntegral_le_integral hintR (Eventually.of_forall fun x => le_max_right _ _)
    rw [measureReal_nicheHθ hP]
    refine le_trans ?_ (le_trans h1 h2)
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : (0:ℝ) ≤ b' - a'),
      hab, smul_eq_mul, hc₀]
    nlinarith [hκ0.le]
  -- combine
  have harea : volume.real (nicheHθ θ ω Θ hP.nonempty h) ≤ volume.real (capHθ θ ω Θ h) := by
    have := hA
    rw [polyAreaθ_eq_areaHθ hP hK.1, ← hh, areaH_eqθ hP] at this
    linarith
  rcases le_or_gt d (2 * c₁) with hcase | hcase
  · exact le_trans hcase (le_max_left _ _)
  · have hc0 : 0 ≤ c₁ := by rw [hc₁]; positivity
    have hL0 : 0 < L := by linarith
    have hkey := hnichevol hL0
    have hdle : κ * L ^ 2 / 8 ≤ d := le_trans hkey (le_trans harea hcapvol)
    have hLd : d / 2 ≤ L := by linarith
    have hd0 : 0 < d := by linarith
    have : κ * (d / 2) ^ 2 / 8 ≤ κ * L ^ 2 / 8 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ d / 2) hLd 2
      nlinarith [hκ0.le]
    have h3 : κ * (d / 2) ^ 2 / 8 ≤ d := this.trans hdle
    have h4 : (κ * d) * d ≤ 32 * d := by linarith [h3]
    have h5 : κ * d ≤ 32 := le_of_mul_le_mul_right h4 hd0
    have hfinal : d ≤ 32 / κ := by
      rw [le_div_iff₀ hκ0]
      linarith
    exact le_trans hfinal (le_max_right _ _)

omit hP in
/-- A uniform ball containing every polygon cap with `C ∈ K` and `A_Θ(K) ≥ 0`; the radius
depends only on `θ`, `ω` and one angle `t₁`, not on the angle set. -/
theorem exists_ballθ (hs : Setup θ ω) {t₁ : ℝ} (ht0 : 0 < t₁) (htω : t₁ < ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ (Θ' : Finset ℝ) (_hP' : PolySetupθ θ ω Θ'), t₁ ∈ Θ' → ∀ K : Set ℝ²,
      IsPolyCapθ θ ω Θ' K → topC θ ω ∈ K → 0 ≤ polyAreaθ θ ω Θ' K →
        K ⊆ Metric.closedBall (0 : ℝ²) R := by
  rcases hs.ω_le.lt_or_eq with hlt | hωθ
  · refine ⟨(sin (θ - ω))⁻¹ + 1, ?_, fun Θ' _ _ K hK _ _ => subset_ball_of_ltθ hs hK.1 hlt⟩
    have : 0 < sin (θ - ω) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
    positivity
  · have hsa : 0 < sin (al θ t₁) := by
      rw [sin_al_eq]; exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [hs.θ_le]⟩
    have hca : 0 < cos (al θ t₁) := by
      rw [cos_al_eq]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le, pi_pos])
    have hsb : 0 < sin (be t₁) := by
      rw [sin_be_eq]; exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [hs.θ_le]⟩
    have hcb : 0 < -cos (be t₁) := by
      rw [cos_be_eq, neg_neg]
      exact Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [hs.θ_le, pi_pos])
    set B := max (2 * ((cos (al θ t₁))⁻¹ + (-cos (be t₁))⁻¹))
      (32 / min (cos (al θ t₁) / sin (al θ t₁)) (-cos (be t₁) / sin (be t₁))) with hB
    have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
    refine ⟨B + 1, by linarith, fun Θ' hP' ht₁ K hK ho hA => ?_⟩
    have hwidth := width_le_of_area_nonnegθ hP' hωθ ht₁ hK hA
    have hoω0 : topC θ ω 0 = 0 := by rw [topC_zero, hωθ, sub_self, zero_div, tan_zero]
    have h0 : (0 : ℝ) ≤ supportFn K 0 := by
      have hle := hK.1.inner_le ho 0
      rw [inner_u_zero, hoω0] at hle
      exact hle
    have hπ : (0 : ℝ) ≤ supportFn K π := by
      have hle := hK.1.inner_le ho π
      rw [inner_u_pi, hoω0, neg_zero] at hle
      exact hle
    intro p hp
    rw [mem_closedBall_zero_iff]
    have hy : 0 ≤ p 1 ∧ p 1 ≤ 1 := (hK.1.subset_Pθ hp).1
    have hx1 : p 0 ≤ supportFn K 0 := by
      have := hK.1.inner_le hp 0
      rwa [inner_u_zero] at this
    have hx2 : -p 0 ≤ supportFn K π := by
      have hle := hK.1.inner_le hp π
      rwa [inner_u_pi] at hle
    refine norm_le_add_of_abs_coord_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)

end Bound2

/-! ## Theorem 6.3.3: existence of a maximum polygon cap -/

section Exists

/-- `⟪C, u_φ⟫ = cos(γ − ε/2) / cos(ε/2)` for `u_φ = (sin γ, cos γ)`. -/
lemma topC_inner_eq (hs : Setup θ ω) (γ : ℝ) :
    tan ((θ - ω) / 2) * sin γ + cos γ = cos (γ - (θ - ω) / 2) / cos ((θ - ω) / 2) := by
  have hc2 : 0 < cos ((θ - ω) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hs.ω_le], by linarith [hs.θ_le, hs.ω_pos, pi_pos]⟩
  rw [tan_eq_sin_div_cos, cos_sub]
  field_simp
  ring

lemma cos_le_cos_half (hs : Setup θ ω) {γ : ℝ} (h0 : θ - ω ≤ γ) (h1 : γ ≤ π) :
    cos (γ - (θ - ω) / 2) ≤ cos ((θ - ω) / 2) :=
  cos_le_cos_of_nonneg_of_le_pi (by linarith [hs.ω_le]) (by linarith [hs.ω_le]) (by linarith)

variable (hP : PolySetupθ θ ω Θ)
include hP

/-- `⟪C, u_s⟫ ≤ 1` for every `s ∈ Θ⋄`. -/
lemma inner_topC_le_one {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ) : ⟪topC θ ω, u s⟫ ≤ 1 := by
  have hset := hP.setup
  have hc2 : 0 < cos ((θ - ω) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hset.ω_le], by linarith [hset.θ_le, hset.ω_pos, pi_pos]⟩
  rcases mem_diamondθFin_iff.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hsf
  · obtain ⟨ht0, htω⟩ := hP.mem_Θ ht
    rw [inner_u_al, topC_zero, topC_one, one_mul, topC_inner_eq hset, div_le_one hc2]
    exact cos_le_cos_half hset (by linarith) (by linarith [hset.θ_le, pi_pos])
  · obtain ⟨ht0, htω⟩ := hP.mem_Θ ht
    have htan : 0 ≤ tan ((θ - ω) / 2) :=
      tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hset.ω_le])
        (by linarith [hset.θ_le, hset.ω_pos, pi_pos])
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith [hset.θ_le,
      hset.ω_le, pi_pos])
    rw [inner_u_be, topC_zero, topC_one, one_mul]
    nlinarith [mul_nonneg htan hst, cos_le_one t]
  · rcases mem_fanθFin.1 hsf with hs' | hs' <;> rw [hs']
    · exact le_of_eq (inner_topC_u_al hset)
    · exact le_of_eq (inner_topC_pi_div_two θ ω)

/-- The polygon cap with all support values equal to `1` has an empty niche. -/
lemma nicheH_one_eq_emptyθ : nicheHθ θ ω Θ hP.nonempty (fun _ => 1) = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨hlow, t, ht, h1, h2⟩ := (mem_nicheH_iffθ hP).1 hp
  have hy : (0 : ℝ) ≤ p 1 := by
    have := hlow (π / 2) (pi_div_two_mem_fanθFin θ ω)
    rwa [inner_u_pi_div_two, sub_self] at this
  obtain ⟨ht0, htω⟩ := hP.mem_Θ ht
  have hset := hP.setup
  have hst : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [hset.θ_lt_pi,
    hset.ω_le])
  have hsγ : 0 < sin (θ - t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hset.ω_le]) (by linarith [hset.θ_lt_pi])
  simp only [sub_self] at h1 h2
  rw [inner_u_al] at h1
  rw [inner_u_be] at h2
  -- `sin θ · p₁ = sin t ⟪p, u_α⟫ + sin(θ − t) ⟪p, u_β⟫ < 0`
  have e : sin θ = sin t * cos (θ - t) + sin (θ - t) * cos t := by
    have := sin_add t (θ - t)
    rw [add_sub_cancel] at this
    linarith [this, mul_comm (cos t) (sin (θ - t))]
  nlinarith [mul_pos hst (neg_pos.2 h1), mul_pos hsγ (neg_pos.2 h2), mul_nonneg hy hset.sin_pos.le]

/-- The starting polygon cap `K₁` (all support values `1`). -/
theorem isPolyCap_oneθ : IsPolyCapθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := by
  have hset := hP.setup
  have hoω : topC θ ω ∈ capHθ θ ω Θ (fun _ => 1) := by
    refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => inner_topC_le_one hP hs⟩
    rw [sub_self]
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
    · rw [inner_topC_u_al hset]; norm_num
    · rw [inner_topC_pi_div_two]; norm_num
  have hzero : (0 : ℝ²) ∈ capHθ θ ω Θ (fun _ => 1) := by
    refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [inner_zero_left] <;> norm_num
  refine isPolyCap_capHθ hP rfl rfl (fun s hs => ?_) (fun s hs => ?_)
  · refine ⟨topC θ ω, hoω, ?_⟩
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
    · exact inner_topC_u_al hset
    · exact inner_topC_pi_div_two θ ω
  · exact ⟨0, hzero, by rw [inner_zero_left]; norm_num⟩

lemma topC_mem_capH_one : topC θ ω ∈ capHθ θ ω Θ (fun _ => 1) := by
  refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => inner_topC_le_one hP hs⟩
  rw [sub_self]
  rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
  · rw [inner_topC_u_al hP.setup]; norm_num
  · rw [inner_topC_pi_div_two]; norm_num

/-- `A_Θ(K₁) ≥ 0` for the starting polygon cap. -/
lemma polyArea_one_nonnegθ : 0 ≤ polyAreaθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := by
  set K₁ := capHθ θ ω Θ (fun _ => 1) with hK₁def
  have hK₁ : IsPolyCapθ θ ω Θ K₁ := isPolyCap_oneθ hP
  have hniche : polyNicheθ θ ω Θ K₁ = ∅ := by
    rw [polyNicheθ_eq_nicheHθ hP hK₁.1]
    refine subset_antisymm ?_ (empty_subset _)
    rw [← nicheH_one_eq_emptyθ hP]
    refine nicheH_monoθ hP (fun s hs => ?_) (fun s hs => ?_)
    · exact supportFn_capH_leθ hP _ hs hK₁.1.nonempty
    · rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
      · exact hK₁.1.supp_end.symm
      · exact hK₁.1.supp_top.symm
  rw [polyAreaθ, hniche, measure_empty, ENNReal.toReal_zero, sub_zero]
  positivity

omit hP in
/-- Every cap touches the two lower fan lines. -/
lemma exists_lower_pointθ {K : Set ℝ²} (hK : IsCapθ θ ω K) {s : ℝ} (hs : s ∈ fanθFin θ ω) :
    ∃ p ∈ K, ⟪p, u s⟫ = supportFn K s - 1 := by
  rcases mem_fanθFin.1 hs with hs' | hs'
  · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ ω + π)
    refine ⟨p, hp, ?_⟩
    rw [hs', hK.supp_end]
    rw [hK.supp_end_pi, u_add_pi, inner_neg_right] at hps
    linarith
  · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (3 * π / 2)
    refine ⟨p, hp, ?_⟩
    rw [hs', hK.supp_top]
    rw [hK.supp_floor, u_three_pi_div_two, inner_neg_right] at hps
    linarith

/-- **Theorem 6.3.3** (Baek's Theorem 3.4.3). A maximum polygon cap exists. -/
theorem exists_isMaxPolyCapθ : ∃ K, IsMaxPolyCapθ θ ω Θ K := by
  classical
  obtain ⟨t₁, ht₁⟩ := hP.nonempty
  obtain ⟨R, hR0, hRball'⟩ := exists_ballθ hP.setup (hP.mem_Θ ht₁).1 (hP.mem_Θ ht₁).2
  have hRball : ∀ K : Set ℝ², IsPolyCapθ θ ω Θ K → topC θ ω ∈ K → 0 ≤ polyAreaθ θ ω Θ K →
      K ⊆ Metric.closedBall (0 : ℝ²) R := fun K => hRball' Θ hP ht₁ K
  set S : Set ℝ := {A | ∃ K, IsPolyCapθ θ ω Θ K ∧ topC θ ω ∈ K ∧ 0 ≤ polyAreaθ θ ω Θ K ∧
    polyAreaθ θ ω Θ K = A} with hSdef
  -- `S` is nonempty
  have hK₁ : IsPolyCapθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := isPolyCap_oneθ hP
  have hoω₁ : topC θ ω ∈ capHθ θ ω Θ (fun _ => 1) := topC_mem_capH_one hP
  have hSne : S.Nonempty :=
    ⟨_, capHθ θ ω Θ (fun _ => 1), hK₁, hoω₁, polyArea_one_nonnegθ hP, rfl⟩
  -- `S` is bounded above
  have hballfin : volume (Metric.closedBall (0 : ℝ²) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : ℝ²) R).measure_lt_top.ne
  have hbdd : BddAbove S := by
    refine ⟨volume.real (Metric.closedBall (0 : ℝ²) R), fun A hA => ?_⟩
    obtain ⟨K, hK, ho, hA0, rfl⟩ := hA
    have h1 : volume.real (polyCapθ θ ω Θ K) ≤ volume.real (Metric.closedBall (0 : ℝ²) R) := by
      refine measureReal_mono ?_ hballfin
      rw [polyCapθ_eq_capHθ hP hK.1, capH_supportFnθ hP hK]
      exact hRball K hK ho hA0
    have h2 : (0 : ℝ) ≤ volume.real (polyNicheθ θ ω Θ K) := measureReal_nonneg
    rw [polyAreaθ]
    simp only [← measureReal_def]
    linarith
  set A' := sSup S with hA'
  -- a maximizing sequence
  have hseq : ∀ n : ℕ, ∃ K : Set ℝ², IsPolyCapθ θ ω Θ K ∧ topC θ ω ∈ K ∧ 0 ≤ polyAreaθ θ ω Θ K ∧
      A' - 1 / (n + 1) < polyAreaθ θ ω Θ K := by
    intro n
    have hlt : A' - 1 / (n + 1) < A' := by
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
    obtain ⟨A, hAS, hAlt⟩ := exists_lt_of_lt_csSup hSne hlt
    obtain ⟨K, hK, ho, hA0, rfl⟩ := hAS
    exact ⟨K, hK, ho, hA0, hAlt⟩
  choose Ks hKs hKo hKA0 hKlt using hseq
  -- Blaschke selection
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, hLball, hLtend⟩ :=
    exists_tendsto_hausdorffDist (K := Ks) (fun n => (hKs n).1.isCompact)
      (fun n => (hKs n).1.nonempty) (fun n => (hKs n).1.convex)
      (fun n => hRball _ (hKs n) (hKo n) (hKA0 n))
  set h' := supportFn L with hh'
  -- the support values converge
  have hconv : ∀ s : ℝ, Tendsto (fun n => supportFn (Ks (φ n)) s) atTop (𝓝 (h' s)) := by
    intro s
    have hb : ∀ n, |supportFn (Ks (φ n)) s - h' s| ≤ Metric.hausdorffDist (Ks (φ n)) L := fun n =>
      abs_supportFn_sub_le_hausdorffDist (hKs (φ n)).1.isCompact hLc
        (hKs (φ n)).1.nonempty hLne s
    have := squeeze_zero_norm' (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]; exact hb n) hLtend
    exact tendsto_sub_nhds_zero_iff.1 this
  -- the limit has the right support values
  have hvals : ∀ s : ℝ, (∀ n, supportFn (Ks (φ n)) s = 1) → h' s = 1 := by
    intro s hs
    have hts := hconv s
    simp only [hs] at hts
    exact tendsto_nhds_unique hts tendsto_const_nhds
  have hvals0 : ∀ s : ℝ, (∀ n, supportFn (Ks (φ n)) s = 0) → h' s = 0 := by
    intro s hs
    have hts := hconv s
    simp only [hs] at hts
    exact tendsto_nhds_unique hts tendsto_const_nhds
  have hω' : h' (al θ ω) = 1 := hvals _ fun n => (hKs (φ n)).1.supp_end
  have hπ' : h' (π / 2) = 1 := hvals (π / 2) fun n => (hKs (φ n)).1.supp_top
  have hωπ' : h' (al θ ω + π) = 0 := hvals0 _ fun n => (hKs (φ n)).1.supp_end_pi
  have h3π' : h' (3 * π / 2) = 0 := hvals0 _ fun n => (hKs (φ n)).1.supp_floor
  -- `L ⊆ capHθ h'`
  have hLsub : L ⊆ capHθ θ ω Θ h' := by
    intro p hp
    refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => le_supportFn hLc hp s⟩
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
    · rw [hω', sub_self]
      have hb := le_supportFn hLc hp (al θ ω + π)
      rw [← hh', hωπ', u_add_pi, inner_neg_right] at hb
      linarith
    · rw [hπ', sub_self]
      have hb := le_supportFn hLc hp (3 * π / 2)
      rw [← hh', h3π', u_three_pi_div_two, inner_neg_right] at hb
      linarith
  -- `capHθ h'` is a polygon cap
  have hpoly : IsPolyCapθ θ ω Θ (capHθ θ ω Θ h') := by
    refine isPolyCap_capHθ hP hω' hπ' (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hLc hLne s
      rw [← hh'] at hps
      exact ⟨p, hLsub hp, hps⟩
    · rcases mem_fanθFin.1 hs with hs' | hs'
      · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hLc hLne (al θ ω + π)
        rw [← hh', hωπ', u_add_pi, inner_neg_right] at hps
        refine ⟨p, hLsub hp, ?_⟩
        rw [hs', hω']
        linarith
      · obtain ⟨p, hp, hps⟩ := exists_supportFn_eq hLc hLne (3 * π / 2)
        rw [← hh', h3π', u_three_pi_div_two, inner_neg_right] at hps
        refine ⟨p, hLsub hp, ?_⟩
        rw [hs', hπ']
        linarith
  -- the areas converge
  have hareaconv : Tendsto (fun n => areaHθ θ ω Θ hP.nonempty (supportFn (Ks (φ n)))) atTop
      (𝓝 (areaHθ θ ω Θ hP.nonempty h')) := by
    refine tendsto_areaH_of_tendstoθ hP (c := fun n => min 1 (Metric.hausdorffDist (Ks (φ n)) L))
      (fun n => le_min zero_le_one Metric.hausdorffDist_nonneg) ?_ ?_
    · have hev : ∀ᶠ n in atTop, Metric.hausdorffDist (Ks (φ n)) L ≤ 1 :=
        hLtend.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))
      filter_upwards [hev] with n hn
      refine ⟨fun s _ => ?_, min_le_left _ _⟩
      rw [min_eq_right hn]
      exact abs_supportFn_sub_le_hausdorffDist (hKs (φ n)).1.isCompact hLc
        (hKs (φ n)).1.nonempty hLne s
    · have : Tendsto (fun n => min 1 (Metric.hausdorffDist (Ks (φ n)) L)) atTop (𝓝 (min 1 0)) :=
        tendsto_const_nhds.min hLtend
      simpa using this
  -- the limit attains the supremum
  have hAreaKs : ∀ n, polyAreaθ θ ω Θ (Ks (φ n)) = areaHθ θ ω Θ hP.nonempty
      (supportFn (Ks (φ n))) := fun n => polyAreaθ_eq_areaHθ hP (hKs (φ n)).1
  have hAlim : Tendsto (fun n => polyAreaθ θ ω Θ (Ks (φ n))) atTop
      (𝓝 (areaHθ θ ω Θ hP.nonempty h')) := by
    simpa [hAreaKs] using hareaconv
  have hle : ∀ n, polyAreaθ θ ω Θ (Ks (φ n)) ≤ A' := fun n =>
    le_csSup hbdd ⟨Ks (φ n), hKs (φ n), hKo (φ n), hKA0 (φ n), rfl⟩
  have hge : Tendsto (fun n : ℕ => A' - 1 / (φ n + 1)) atTop (𝓝 A') := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (φ n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.tendsto_atTop)
    simpa using tendsto_const_nhds.sub h1
  have hAeq : areaHθ θ ω Θ hP.nonempty h' = A' := by
    refine le_antisymm (le_of_tendsto_of_tendsto' hAlim tendsto_const_nhds hle) ?_
    refine le_of_tendsto_of_tendsto' hge hAlim fun n => (hKlt (φ n)).le
  -- `o_ω` survives in the limit
  have hoL : topC θ ω ∈ L := by
    have hb : ∀ n, Metric.infDist (topC θ ω) L ≤ Metric.hausdorffDist (Ks (φ n)) L := fun n =>
      Metric.infDist_le_hausdorffDist_of_mem (hKo (φ n))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hKs (φ n)).1.nonempty hLne
          (hKs (φ n)).1.isCompact.isBounded hLc.isBounded)
    have hdist : Tendsto (fun _ : ℕ => Metric.infDist (topC θ ω) L) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Metric.infDist_nonneg) hb hLtend
    have hz : Metric.infDist (topC θ ω) L = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hdist
    exact (hLc.isClosed.mem_iff_infDist_zero hLne).2 hz
  -- the maximizer
  refine ⟨capHθ θ ω Θ h', hpoly, hLsub hoL, ?_⟩
  -- maximality over all polygon caps
  intro K' hK'
  have hA'ge : polyAreaθ θ ω Θ (capHθ θ ω Θ h') ≥ A' := by
    rw [polyAreaθ_eq_areaHθ hP hpoly.1, ← hAeq]
    exact areaH_le_areaH_supportFnθ hP hω' hπ' hpoly
  rcases lt_or_ge (polyAreaθ θ ω Θ K') 0 with hneg | hnonneg
  · have : 0 ≤ A' := le_csSup hbdd ⟨capHθ θ ω Θ (fun _ => 1), hK₁, hoω₁,
      polyArea_one_nonnegθ hP, rfl⟩ |>.trans' (polyArea_one_nonnegθ hP)
    linarith
  · by_cases hωπ : ω = θ
    · -- translate horizontally so that the translate contains `o_ω`
      obtain ⟨q, hqK, hq⟩ := exists_supportFn_eq hK'.1.isCompact hK'.1.nonempty (π / 2)
      rw [hK'.1.supp_top, inner_u_pi_div_two] at hq
      set w : ℝ² := pt (-(q 0)) 0 with hw
      set h'' := transH (supportFn K') w with hh''
      have hwπ : ⟪w, u (π / 2)⟫ = 0 := by rw [inner_u_pi_div_two, hw, pt_one]
      have hwω : ⟪w, u (al θ ω)⟫ = 0 := by
        rw [show al θ ω = π / 2 by rw [hωπ]; simp only [al]; ring]; exact hwπ
      have hcapH' : capHθ θ ω Θ (supportFn K') = K' := capH_supportFnθ hP hK'
      have hmem : ∀ p : ℝ², p + w ∈ capHθ θ ω Θ h'' ↔ p ∈ K' := by
        intro p
        rw [hh'', capH_transHθ hP, mem_preimage, add_sub_cancel_right, hcapH']
      have hh''ω : h'' (al θ ω) = 1 := by
        rw [hh'', transH, hwω, add_zero, hK'.1.supp_end]
      have hh''π : h'' (π / 2) = 1 := by
        rw [hh'', transH, hwπ, add_zero, hK'.1.supp_top]
      have hAp : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h'', ⟪p, u s⟫ = h'' s := by
        intro s hs
        obtain ⟨p₀, hp₀, hp₀s⟩ := exists_supportFn_eq hK'.1.isCompact hK'.1.nonempty s
        exact ⟨p₀ + w, (hmem p₀).2 hp₀, by rw [inner_add_left, hp₀s, hh'', transH]⟩
      have hBp : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h'', ⟪p, u s⟫ = h'' s - 1 := by
        intro s hs
        obtain ⟨p₀, hp₀, hp₀s⟩ := exists_lower_pointθ hK'.1 hs
        refine ⟨p₀ + w, (hmem p₀).2 hp₀, ?_⟩
        rw [inner_add_left, hp₀s, hh'', transH]
        ring
      have hpoly'' : IsPolyCapθ θ ω Θ (capHθ θ ω Θ h'') := isPolyCap_capHθ hP hh''ω hh''π hAp hBp
      have hoω'' : topC θ ω ∈ capHθ θ ω Θ h'' := by
        have hqw : topC θ ω = q + w := by
          ext i
          fin_cases i <;> simp [topC, hw, hq, hωπ]
        rw [hqw]
        exact (hmem q).2 hqK
      have harea'' : areaHθ θ ω Θ hP.nonempty h'' = polyAreaθ θ ω Θ K' := by
        rw [hh'', areaH_transHθ hP, polyAreaθ_eq_areaHθ hP hK'.1]
      have hge'' : polyAreaθ θ ω Θ K' ≤ polyAreaθ θ ω Θ (capHθ θ ω Θ h'') := by
        rw [polyAreaθ_eq_areaHθ hP hpoly''.1, ← harea'']
        exact areaH_le_areaH_supportFnθ hP hh''ω hh''π hpoly''
      have hmem'' : polyAreaθ θ ω Θ (capHθ θ ω Θ h'') ∈ S :=
        ⟨capHθ θ ω Θ h'', hpoly'', hoω'', le_trans hnonneg hge'', rfl⟩
      have := le_csSup hbdd hmem''
      linarith
    · have hoK' : topC θ ω ∈ K' :=
        topC_mem hP.setup hK'.1 (lt_of_le_of_ne hP.setup.ω_le hωπ)
      have : polyAreaθ θ ω Θ K' ≤ A' := le_csSup hbdd ⟨K', hK', hoK', hnonneg, rfl⟩
      linarith

end Exists

end AngledSofa.Acute
