import SofaProof.Acute.AleQ
import SofaProof.Acute.NicheArea

/-!
# The core of the niche: corner facts for Lemma 9.5.3

Standing conventions of Chapter 9: `0 < θ ≤ π/2`, `0 < φ < θ/2`, `χ = θ − φ`, and
`K ∈ K^i_θ`. Write `q_K = (X, Y)` for the inner corner (`innerC`). This file collects the facts
about `q_K` on the core `I = [φ, χ]` and about the region below it that the proof of
**Lemma 9.5.3** uses.

* `ac_innerC_coord'`: the coordinates of `q_K` are absolutely continuous on every interval
  (the `θ ≤ π/2` version of `NicheArea.ac_innerC_coord`).
* `hasDerivAt_innerC_coord`: under (I1), `q_K` is differentiable on `(0, θ)`.
* `deriv_X_neg`, `strictAntiOn_X`: under (I2), `q₁' < 0` on `(0, θ)` (Section 9.4).
* `core_le_right`, `core_le_left`: on `I`, `q_K` lies weakly outside both tail half-planes
  (Lemma 9.4.5).
* `mem_core`, `mem_right`, `mem_left`: the points below the core, and below the downward rays
  of the two cuts, lie in `N(K) ∖ (H̆^R ∪ H̆^L)` (proof of Lemma 9.5.3, with Lemma 9.4.3).
-/

noncomputable section

namespace AngledSofa.Acute.Core

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {K : Set ℝ²}

theorem sin_ne (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'

theorem one_add_cos_ne (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : 1 + cos θ ≠ 0 := by
  have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩; linarith

/-- The coordinates of the inner corner are absolutely continuous on every interval. -/
theorem ac_innerC_coord' (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) (i : Fin 2)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t => innerC θ K t i) a b := by
  have hs := sin_ne hθ0 hθ1
  have hc := one_add_cos_ne hθ0 hθ1
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  have ha := (hLa.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hb := (hLb.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have h1 : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hct : AbsolutelyContinuousOnInterval (fun t => cos t) a b :=
    contDiff_cos.contDiffOn.absolutelyContinuousOnInterval
  have hst : AbsolutelyContinuousOnInterval (fun t => sin t) a b :=
    contDiff_sin.contDiffOn.absolutelyContinuousOnInterval
  have hcθt : AbsolutelyContinuousOnInterval (fun t => cos (θ - t)) a b :=
    (show ContDiff ℝ 1 fun t => cos (θ - t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hsθt : AbsolutelyContinuousOnInterval (fun t => sin (θ - t)) a b :=
    (show ContDiff ℝ 1 fun t => sin (θ - t) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  fin_cases i
  · have := ((hct.fun_mul (ha.fun_sub h1)).fun_sub (hcθt.fun_mul (hb.fun_sub h1))).const_mul
      (sin θ)⁻¹
    convert this using 1
    funext t
    show innerC θ K t 0 = _
    rw [eq_inv_mul_iff_mul_eq₀ hs, mul_comm, innerC_zero_mul_sin hs hc]
  · have := ((hst.fun_mul (ha.fun_sub h1)).fun_add (hsθt.fun_mul (hb.fun_sub h1))).const_mul
      (sin θ)⁻¹
    convert this using 1
    funext t
    show innerC θ K t 1 = _
    rw [eq_inv_mul_iff_mul_eq₀ hs, mul_comm, innerC_one_mul_sin hs hc]

section inj

variable (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) (hI : InjCond θ K)
include hθ0 hθ1 hK hI

/-- Under (I1) the inner corner is differentiable on `(0, θ)` (Lemma 7.1.1). -/
theorem hasDerivAt_innerC' {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (innerC θ K) (deriv (innerC θ K) t) t := by
  have h := (hI.hasDerivWithinAt_innerC hK (Setup.self hθ0 hθ1)
    (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [h.deriv]; exact h

theorem hasDerivAt_innerC_coord {t : ℝ} (ht : t ∈ Ioo 0 θ) (i : Fin 2) :
    HasDerivAt (fun s => innerC θ K s i) (deriv (innerC θ K) t i) t := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_innerC' hθ0 hθ1 hK hI ht)
  exact h

/-- Under (I2), `q₁' < 0` on `(0, θ)` (Section 9.4). -/
theorem deriv_X_neg {t : ℝ} (ht : t ∈ Ioo 0 θ) : deriv (fun s => innerC θ K s 0) t < 0 := by
  have hS := Setup.self hθ0 hθ1
  have hsn := hS.sin_pos
  have hτ := tan_half_mul_one_add_cos hsn.ne'
  have hc1 : 0 < 1 + cos θ := by
    have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩; linarith
  have hinv : (1 + cos θ)⁻¹ = tan (θ / 2) / sin θ := by
    rw [eq_div_iff hsn.ne', ← hτ]; field_simp
  have hX : (fun s => innerC θ K s 0) = fun s => ⟪innerC θ K s, u 0⟫ := by
    funext s; rw [inner_u_zero]
  rw [hX, (hI.hasDerivAt_inner_innerC hK hS ht _).deriv]
  have e1 : ⟪v (al θ t), u 0⟫ = -cos (θ - t) := by
    rw [inner_v_u_eq_sin, show (0 : ℝ) - al θ t = -(π / 2 - (θ - t)) by simp only [al]; ring,
      sin_neg, sin_pi_div_two_sub]
  have e2 : ⟪v (be t), u 0⟫ = -cos t := by
    rw [inner_v_u_eq_sin, show (0 : ℝ) - be t = -(t + π / 2) by simp only [be]; ring,
      sin_neg, sin_add_pi_div_two]
  have hA : 0 < cos (θ - t) := cos_pos_of_mem_Ioo ⟨by linarith [ht.2, pi_pos], by
    linarith [ht.1]⟩
  have hB : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have hf := hI.f_gt t ht
  rw [hI.armFp_eq hK (Ioo_subset_Ico_self ht)] at hf
  have hg := hI.g_gt t ht
  rw [e1, e2, hinv]
  have key : (sin θ)⁻¹ * (armGp θ K t * -cos (θ - t) + armFm θ K t * -cos t) -
      tan (θ / 2) / sin θ * (-cos (θ - t) + -cos t) =
      -((armGp θ K t - tan (θ / 2)) * cos (θ - t) + (armFm θ K t - tan (θ / 2)) * cos t) /
        sin θ := by ring
  rw [key]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos (sub_pos.2 hg) hA)
    (mul_pos (sub_pos.2 hf) hB))) hsn

theorem continuousOn_X : ContinuousOn (fun s => innerC θ K s 0) (Icc 0 θ) := by
  have h := hI.continuousOn_innerC hK (Setup.self hθ0 hθ1)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn h

theorem continuousOn_Y : ContinuousOn (fun s => innerC θ K s 1) (Icc 0 θ) := by
  have h := hI.continuousOn_innerC hK (Setup.self hθ0 hθ1)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn h

/-- `q₁` is strictly decreasing on `[0, θ]`. -/
theorem strictAntiOn_X : StrictAntiOn (fun s => innerC θ K s 0) (Icc 0 θ) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 θ) (continuousOn_X hθ0 hθ1 hK hI) ?_
  intro t ht
  rw [interior_Icc] at ht
  exact deriv_X_neg hθ0 hθ1 hK hI ht

/-- **Lemma 9.4.5(1)**: on `[φ, θ]`, `q_K(t) · u_{α(φ)} ≤ a(φ) − 1`. -/
theorem core_le_right (hφ0 : 0 < φ) (hφθ : φ < θ) {t : ℝ} (ht : t ∈ Icc φ θ) :
    ⟪innerC θ K t, u (al θ φ)⟫ ≤ supportFn K (al θ φ) - 1 := by
  have hm := (hI.strictAntiOn_innerC_al hK (Setup.self hθ0 hθ1) hφ0 hφθ).antitoneOn
    ⟨le_rfl, hφθ.le⟩ ht ht.1
  rwa [inner_innerC_u_al (sin_ne hθ0 hθ1) (one_add_cos_ne hθ0 hθ1)] at hm

/-- **Lemma 9.4.5(2)**: on `[0, χ]`, `q_K(t) · u_{β(χ)} ≤ b(χ) − 1`. -/
theorem core_le_left (hφ0 : 0 < φ) (hφθ : φ < θ) {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) :
    ⟪innerC θ K t, u (be (θ - φ))⟫ ≤ supportFn K (be (θ - φ)) - 1 := by
  have hm := (hI.strictMonoOn_innerC_be hK (Setup.self hθ0 hθ1) hφ0 hφθ).monotoneOn
    ht ⟨by linarith, le_rfl⟩ ht.2
  rwa [inner_innerC_u_be (sin_ne hθ0 hθ1) (one_add_cos_ne hθ0 hθ1)] at hm

end inj

/-! ## Points of the core region -/

/-- The region of Lemma 9.5.3: the niche outside both tail half-planes. -/
def coreSet (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  nicheθ θ θ K \ (hpB θ K φ ∪ hpD K (θ - φ))

theorem measurableSet_coreSet (θ φ : ℝ) (K : Set ℝ²) : MeasurableSet (coreSet θ φ K) :=
  (measurableSet_nicheθ θ θ K).diff
    ((isClosed_hpB θ K φ).measurableSet.union (isClosed_hpD K (θ - φ)).measurableSet)

theorem mem_coreSet {p : ℝ²} {t : ℝ} (ht : t ∈ Ioo 0 θ) (hp1 : 0 ≤ p 1)
    (ha : ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1)
    (hb : ⟪p, u (be t)⟫ < supportFn K (be t) - 1)
    (hR : ⟪p, u (al θ φ)⟫ < supportFn K (al θ φ) - 1)
    (hL : ⟪p, u (be (θ - φ))⟫ < supportFn K (be (θ - φ)) - 1) : p ∈ coreSet θ φ K := by
  refine ⟨⟨⟨hp1, ?_⟩, mem_iUnion₂.2 ⟨t, ht, ha, hb⟩⟩, ?_⟩
  · rw [al_self, inner_u_pi_div_two]; exact hp1
  · rintro (h | h)
    · exact absurd h (not_le.2 hR)
    · exact absurd h (not_le.2 hL)

section region

variable (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφ1 : φ < θ / 2)
include hθ0 hθ1 hφ0 hφ1

/-- The points straight below the core belong to the core region. -/
theorem mem_core (hK : IsCapθ θ θ K) (hI : InjCond θ K) {t y : ℝ} (ht : t ∈ Ioo φ (θ - φ))
    (hy0 : 0 ≤ y) (hy : y < innerC θ K t 1) : !₂[innerC θ K t 0, y] ∈ coreSet θ φ K := by
  have hpi := pi_pos
  have hs := sin_ne hθ0 hθ1
  have hc := one_add_cos_ne hθ0 hθ1
  have ht0 : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcθt : 0 < cos (θ - t) := cos_pos_of_mem_Ioo ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e0 : (!₂[innerC θ K t 0, y] : ℝ²) 0 = innerC θ K t 0 := by simp
  have e1 : (!₂[innerC θ K t 0, y] : ℝ²) 1 = y := by simp
  have hR := core_le_right hθ0 hθ1 hK hI hφ0 (by linarith) ⟨ht.1.le, ht0.2.le⟩
  have hL := core_le_left hθ0 hθ1 hK hI hφ0 (by linarith) ⟨ht0.1.le, ht.2.le⟩
  refine mem_coreSet ht0 (by rw [e1]; exact hy0) ?_ ?_ ?_ ?_
  · have h := inner_innerC_u_al hs hc K t
    rw [inner_u_al] at h ⊢
    rw [e0, e1, ← h]
    nlinarith [mul_lt_mul_of_pos_right hy hcθt]
  · have h := inner_innerC_u_be hs hc K t
    rw [inner_u_be] at h ⊢
    rw [e0, e1, ← h]
    nlinarith [mul_lt_mul_of_pos_right hy hct]
  · rw [inner_u_al] at hR ⊢
    rw [e0, e1]
    nlinarith [mul_lt_mul_of_pos_right hy hcχ]
  · rw [inner_u_be] at hL ⊢
    rw [e0, e1]
    nlinarith [mul_lt_mul_of_pos_right hy hcχ]

/-- The points below the downward ray of the right cut, to the right of `q^R`, belong to the
core region (they lie in the wedge `W_K(φ)`, Lemma 9.4.3). -/
theorem mem_right (hK : IsCapθ θ θ K) (hI : InjCond θ K) {x y : ℝ}
    (hx : innerC θ K φ 0 < x) (hy0 : 0 ≤ y)
    (hy : x * sin (θ - φ) + y * cos (θ - φ) < supportFn K (al θ φ) - 1) :
    !₂[x, y] ∈ coreSet θ φ K := by
  have hpi := pi_pos
  have hs := sin_ne hθ0 hθ1
  have hc := one_add_cos_ne hθ0 hθ1
  have hφ0' : φ ∈ Ioo 0 θ := ⟨hφ0, by linarith⟩
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsum : sin θ = sin φ * cos (θ - φ) + cos φ * sin (θ - φ) := by
    rw [← sin_add, add_sub_cancel]
  have e0 : (!₂[x, y] : ℝ²) 0 = x := by simp
  have e1 : (!₂[x, y] : ℝ²) 1 = y := by simp
  have hqa := inner_innerC_u_al hs hc K φ
  have hqb := inner_innerC_u_be hs hc K φ
  have hL := core_le_left hθ0 hθ1 hK hI hφ0 (by linarith) ⟨hφ0.le, by linarith⟩
  rw [inner_u_al] at hqa
  rw [inner_u_be] at hqb hL
  set X := innerC θ K φ 0
  set Y := innerC θ K φ 1
  refine mem_coreSet hφ0' (by rw [e1]; exact hy0) ?_ ?_ ?_ ?_
  · rw [inner_u_al, e0, e1]; exact hy
  · rw [inner_u_be, e0, e1, ← hqb]
    have h1 : 0 < (x - X) * sin θ := mul_pos (by linarith) hsθ
    have h2 : (y - Y) * cos (θ - φ) < -((x - X) * sin (θ - φ)) := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hcφ
    nlinarith
  · rw [inner_u_al, e0, e1]; exact hy
  · rw [inner_u_be, e0, e1]
    have h1 : X * sin (θ - φ) < x * sin (θ - φ) := mul_lt_mul_of_pos_right hx hsχ
    linarith

/-- The points below the downward ray of the left cut, to the left of `q^L`, belong to the
core region (they lie in the wedge `W_K(χ)`, Lemma 9.4.3). -/
theorem mem_left (hK : IsCapθ θ θ K) (hI : InjCond θ K) {x y : ℝ}
    (hx : x < innerC θ K (θ - φ) 0) (hy0 : 0 ≤ y)
    (hy : -(x * sin (θ - φ)) + y * cos (θ - φ) < supportFn K (be (θ - φ)) - 1) :
    !₂[x, y] ∈ coreSet θ φ K := by
  have hpi := pi_pos
  have hs := sin_ne hθ0 hθ1
  have hc := one_add_cos_ne hθ0 hθ1
  have hχ0 : θ - φ ∈ Ioo 0 θ := ⟨by linarith, by linarith⟩
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsum : sin θ = sin φ * cos (θ - φ) + cos φ * sin (θ - φ) := by
    rw [← sin_add, add_sub_cancel]
  have e0 : (!₂[x, y] : ℝ²) 0 = x := by simp
  have e1 : (!₂[x, y] : ℝ²) 1 = y := by simp
  have hqa := inner_innerC_u_al hs hc K (θ - φ)
  have hqb := inner_innerC_u_be hs hc K (θ - φ)
  have hR := core_le_right hθ0 hθ1 hK hI hφ0 (by linarith) ⟨by linarith, by linarith⟩
    (t := θ - φ)
  rw [inner_u_al, show θ - (θ - φ) = φ by ring] at hqa
  rw [inner_u_al] at hR
  rw [inner_u_be] at hqb
  set X := innerC θ K (θ - φ) 0
  set Y := innerC θ K (θ - φ) 1
  refine mem_coreSet hχ0 (by rw [e1]; exact hy0) ?_ ?_ ?_ ?_
  · rw [inner_u_al, e0, e1, show θ - (θ - φ) = φ by ring, ← hqa]
    have h1 : 0 < (X - x) * sin θ := mul_pos (by linarith) hsθ
    have h2 : (y - Y) * cos (θ - φ) < (x - X) * sin (θ - φ) := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hcφ
    nlinarith
  · rw [inner_u_be, e0, e1]; exact hy
  · rw [inner_u_al, e0, e1]
    have h1 : x * sin (θ - φ) < X * sin (θ - φ) := mul_lt_mul_of_pos_right hx hsχ
    linarith
  · rw [inner_u_be, e0, e1]; exact hy

end region

/-! ## The niche is bounded (`θ ≤ π/2`) -/

/-- The planar estimate behind `nicheθ_bounded'` (the `θ ≤ π/2` version of
`NicheArea.wedge_box`). -/
theorem wedge_box' {p : ℝ²} {t X Y La Lb : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (ht : t ∈ Ioo 0 θ) (hLa0 : 0 ≤ La) (hLb0 : 0 ≤ Lb) (hp1 : 0 ≤ p 1)
    (hα : ⟪p, u (al θ t)⟫ < X) (hβ : ⟪p, u (be t)⟫ < Y)
    (hXb : |X| ≤ La * (θ - t)) (hYb : |Y| ≤ Lb * t) :
    p 0 * 2 ≤ La * π ∧ -(Lb * π) ≤ p 0 * 2 ∧ p 1 * sin θ ≤ (La + Lb) * θ := by
  have hpi := pi_pos
  have ht1 := ht.1
  have ht2 := ht.2
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht1 (by linarith)
  have hsθt : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcθt : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hJ1 := mul_le_sin (x := θ - t) (by linarith) (by linarith)
  have hJ2 := mul_le_sin (x := t) ht1.le (by linarith)
  have e1 := coord_one_mul_sin θ t p
  have e0 := coord_zero_mul_sin θ t p
  have eθ := sin_eq_add θ t
  generalize ⟪p, u (al θ t)⟫ = A' at e1 e0 hα
  generalize ⟪p, u (be t)⟫ = B' at e1 e0 hβ
  generalize p 0 = x at e0 ⊢
  generalize p 1 = y at e1 hp1 ⊢
  have hys : 0 ≤ y * sin θ := mul_nonneg hp1 hs.le
  have hX0 := abs_nonneg X
  have hY0 := abs_nonneg Y
  refine ⟨?_, ?_, ?_⟩
  · have k1 : -(sin t * A') ≤ B' * sin (θ - t) := by linarith
    have k2 : cos (θ - t) * -(sin t * A') ≤ cos (θ - t) * (B' * sin (θ - t)) :=
      mul_le_mul_of_nonneg_left k1 hcθt
    have k3 : x * sin θ * sin (θ - t) = cos t * A' * sin (θ - t) -
        cos (θ - t) * (B' * sin (θ - t)) := by rw [e0]; ring
    have k4 : sin θ * (x * sin (θ - t)) ≤ sin θ * A' := by
      rw [eθ] at k3 ⊢; linarith
    have k5 : x * sin (θ - t) < La * (θ - t) := by
      linarith [le_of_mul_le_mul_left k4 hs, le_abs_self X]
    rcases le_or_gt x 0 with hx | hx
    · nlinarith
    · have k6 : x * (2 / π * (θ - t)) ≤ x * sin (θ - t) := mul_le_mul_of_nonneg_left hJ1 hx.le
      have k7 : (θ - t) * (x * 2) < (θ - t) * (La * π) := by
        have : x * (2 / π * (θ - t)) * π = (θ - t) * (x * 2) := by field_simp
        nlinarith
      exact (lt_of_mul_lt_mul_left k7 (by linarith)).le
  · have k1 : -(sin (θ - t) * B') ≤ A' * sin t := by linarith
    have k2 : cos t * -(sin (θ - t) * B') ≤ cos t * (A' * sin t) :=
      mul_le_mul_of_nonneg_left k1 hct
    have k3 : x * sin θ * sin t = cos t * (A' * sin t) - cos (θ - t) * B' * sin t := by
      rw [e0]; ring
    have k4 : sin θ * (-B') ≤ sin θ * (x * sin t) := by
      rw [eθ] at k3 ⊢; linarith
    have k5 : -(Lb * t) < x * sin t := by
      linarith [le_of_mul_le_mul_left k4 hs, le_abs_self Y]
    rcases le_or_gt 0 x with hx | hx
    · nlinarith
    · have k6 : -x * (2 / π * t) ≤ -x * sin t := mul_le_mul_of_nonneg_left hJ2 (by linarith)
      have k7 : t * (-x * 2) < t * (Lb * π) := by
        have : -x * (2 / π * t) * π = t * (-x * 2) := by field_simp
        nlinarith
      have := lt_of_mul_lt_mul_left k7 ht1.le
      linarith
  · have k1 : sin t * A' ≤ sin t * |X| :=
      mul_le_mul_of_nonneg_left (hα.le.trans (le_abs_self X)) hst.le
    have k2 : sin (θ - t) * B' ≤ sin (θ - t) * |Y| :=
      mul_le_mul_of_nonneg_left (hβ.le.trans (le_abs_self Y)) hsθt.le
    have k3 : sin t * |X| ≤ |X| := mul_le_of_le_one_left hX0 (sin_le_one t)
    have k4 : sin (θ - t) * |Y| ≤ |Y| := mul_le_of_le_one_left hY0 (sin_le_one _)
    have k5 := mul_nonneg hLa0 ht1.le
    have k6 := mul_nonneg hLb0 (show 0 ≤ θ - t by linarith)
    linarith

/-- The niche of a θ-cap lies in a bounded box (`θ ≤ π/2`). -/
theorem nicheθ_bounded' (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) :
    ∃ M, ∀ p ∈ nicheθ θ θ K, |p 0| ≤ M ∧ |p 1| ≤ M := by
  have hpi := pi_pos
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty (K := K)
  have hLa0 : (0 : ℝ) ≤ La := La.coe_nonneg
  have hLb0 : (0 : ℝ) ≤ Lb := Lb.coe_nonneg
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  refine ⟨(La + Lb) * π + (La + Lb) * θ / sin θ, fun p hp => ?_⟩
  obtain ⟨hpF, hpU⟩ := hp
  obtain ⟨t, ht, hα, hβ⟩ := mem_iUnion₂.1 hpU
  simp only [hpLt, mem_ofPred_eq] at hα hβ
  have hp1 : 0 ≤ p 1 := hpF.1
  have ht1 := ht.1
  have ht2 := ht.2
  have hXb : |suppA θ K t - 1| ≤ La * (θ - t) := by
    have := hLa.dist_le_mul t θ
    rwa [Real.dist_eq, Real.dist_eq, ha1, abs_sub_comm t θ,
      abs_of_pos (show (0 : ℝ) < θ - t by linarith)] at this
  have hYb : |suppB K t - 1| ≤ Lb * t := by
    have := hLb.dist_le_mul t 0
    rwa [Real.dist_eq, Real.dist_eq, hb1, sub_zero, abs_of_pos ht1] at this
  obtain ⟨h0u, h0l, h1u⟩ := wedge_box' hθ0 hθ1 ht hLa0 hLb0 hp1 hα hβ hXb hYb
  have hB : 0 ≤ (La + Lb) * θ / sin θ := by positivity
  have hy : p 1 ≤ (La + Lb) * θ / sin θ := by rw [le_div_iff₀ hsθ]; exact h1u
  have hAπ : 0 ≤ (La + Lb) * π := by positivity
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [abs_of_nonneg hp1]; linarith

theorem volume_nicheθ_lt_top' (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) :
    volume (nicheθ θ θ K) < ⊤ := by
  obtain ⟨M, hM⟩ := nicheθ_bounded' hθ0 hθ1 hK
  refine Bornology.IsBounded.measure_lt_top ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * M, fun p hp => ?_⟩
  obtain ⟨h0, h1⟩ := hM p hp
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h0
  have a0 := sq_abs (p 0)
  have a1 := sq_abs (p 1)
  have b0 : |p 0| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have b1 : |p 1| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [norm_nonneg p]

end AngledSofa.Acute.Core
