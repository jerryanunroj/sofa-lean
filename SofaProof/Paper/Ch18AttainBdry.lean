import SofaProof.Paper.Ch18AttainCor

/-!
# Corollary 18.7.1: the boundary of the body is exactly `Γ_{d*}`

`Std.frontier_bodyK_subset_gammaK`: every boundary point of `bodyK θ ε` lies on the curve
`Γ_{d*}` (`gammaK θ ε`). With `Std.gammaK_subset_frontier` this gives
`frontier (bodyK θ ε) = gammaK θ ε` (`Std.frontier_bodyK`). In this precise sense `Γ_{d*}`
bounds the body, and `cor1871'` is Corollary 18.7.1 stated with this equality.

The proof uses the horizontal slices of Ch18AttainArea.

* At a height `|y| < ½`, a point strictly between the ends `xL(y) < x < xR(y)` of the slice is
  interior: the body also contains `P⁺` above and `P⁻` below (`mem_interior_of_four`). So a
  boundary point is an end of its slice, and each end lies on an arc or on one of the two
  inclined segments.
* At the height `y = ½`, the supporting half-plane at `q(0)` and the line `Π⁺` confine the point
  to the top edge `[P⁺, q(0)]`.
* At the height `y = −½`, `Π⁻` gives `x ≥ P⁻₁`. The outer walls at `C(t)`, `t ↓ 0`, give
  `x ≤ C(t)₁` for every `t > 0`, hence `x ≤ C(0)₁`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set Filter Topology MeasureTheory PartialQ
open Teardrop (mem_of_horizontal)

set_option linter.unusedSectionVars false

/-- A point strictly inside a horizontal chord of a convex set, with points of the set strictly
above and strictly below the chord, is an interior point. -/
theorem mem_interior_of_four {S : Set ℝ²} (hS : Convex ℝ S) {x y xa xb xp yp xm ym : ℝ}
    (ha : !₂[xa, y] ∈ S) (hb : !₂[xb, y] ∈ S) (hp : !₂[xp, yp] ∈ S) (hm : !₂[xm, ym] ∈ S)
    (h1 : xa < x) (h2 : x < xb) (h3 : y < yp) (h4 : ym < y) : !₂[x, y] ∈ interior S := by
  have comb : ∀ {u v w z' : ℝ}, !₂[u, v] ∈ S → !₂[w, z'] ∈ S → ∀ s ∈ Icc (0 : ℝ) 1,
      !₂[u + s * (w - u), v + s * (z' - v)] ∈ S := by
    intro u v w z' hu hw s hs
    have := hS hu hw (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1 (by ring)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring
  have c0 : Continuous fun w : ℝ² => w 0 := by fun_prop
  have c1 : Continuous fun w : ℝ² => w 1 := by fun_prop
  set sp : ℝ² → ℝ := fun w => (w 1 - y) / (yp - y) with hsp
  set sm : ℝ² → ℝ := fun w => (y - w 1) / (y - ym) with hsm
  have csp : Continuous sp := by rw [hsp]; fun_prop
  have csm : Continuous sm := by rw [hsm]; fun_prop
  have z0 : sp !₂[x, y] = 0 := by simp [hsp]
  have z1 : sm !₂[x, y] = 0 := by simp [hsm]
  have e1 : ∀ᶠ w in 𝓝 !₂[x, y], xa + sp w * (xp - xa) < w 0 :=
    ContinuousAt.eventually_lt (by fun_prop) c0.continuousAt (by simp [z0, h1])
  have e2 : ∀ᶠ w in 𝓝 !₂[x, y], w 0 < xb + sp w * (xp - xb) :=
    ContinuousAt.eventually_lt c0.continuousAt (by fun_prop) (by simp [z0, h2])
  have e3 : ∀ᶠ w in 𝓝 !₂[x, y], xa + sm w * (xm - xa) < w 0 :=
    ContinuousAt.eventually_lt (by fun_prop) c0.continuousAt (by simp [z1, h1])
  have e4 : ∀ᶠ w in 𝓝 !₂[x, y], w 0 < xb + sm w * (xm - xb) :=
    ContinuousAt.eventually_lt c0.continuousAt (by fun_prop) (by simp [z1, h2])
  have e5 : ∀ᶠ w in 𝓝 !₂[x, y], w 1 < yp :=
    ContinuousAt.eventually_lt c1.continuousAt continuousAt_const (by simp [h3])
  have e6 : ∀ᶠ w in 𝓝 !₂[x, y], ym < w 1 :=
    ContinuousAt.eventually_lt continuousAt_const c1.continuousAt (by simp [h4])
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [e1, e2, e3, e4, e5, e6] with w k1 k2 k3 k4 k5 k6
  have hw : w = !₂[w 0, w 1] := by ext i; fin_cases i <;> simp
  rw [hw]
  rcases le_or_gt y (w 1) with hy | hy
  · have hs : sp w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have hA := comb ha hp _ hs
    have hB := comb hb hp _ hs
    have hyy : y + sp w * (yp - y) = w 1 := by
      rw [hsp]; have : yp - y ≠ 0 := by linarith
      field_simp; ring
    rw [hyy] at hA hB
    exact mem_of_horizontal hS hA hB k1.le k2.le
  · have hs : sm w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have hA := comb ha hm _ hs
    have hB := comb hb hm _ hs
    have hyy : y + sm w * (ym - y) = w 1 := by
      rw [hsm]; have : y - ym ≠ 0 := by linarith
      field_simp; ring
    rw [hyy] at hA hB
    exact mem_of_horizontal hS hA hB k3.le k4.le

variable {θ ε : ℝ}

namespace Std

variable (h : Std θ ε)
include h

theorem A_mem_gammaK {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : pA θ ε u ∈ gammaK θ ε :=
  Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))
theorem C_mem_gammaK {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : pC θ ε u ∈ gammaK θ ε :=
  Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩))
theorem q_mem_gammaK {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : pq θ ε u ∈ gammaK θ ε :=
  Or.inl (Or.inr ⟨u, hu, rfl⟩)

/-- The left end of each slice lies on `Γ_{d*}`: on the slide or on `q`. -/
theorem left_mem_gammaK {y : ℝ} (hy : y ∈ Icc (-(1 / 2)) (1 / 2)) :
    !₂[xLK θ ε y, y] ∈ gammaK θ ε := by
  by_cases h1 : y ≤ qsy θ ε (kap θ ε)
  · rw [h.xLK_line h1]
    refine Or.inr (Or.inl (Or.inl (Or.inl ?_)))
    rw [segment_symm]
    refine mem_of_line (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      h.sin_eps_pos.ne' (by rw [Pm_zero', Pm_one']; exact h.onMinus_P)
      (by rw [pq_zero', pq_one']; exact h.onMinus_q)
      (by rw [Pm_one', pq_one']; exact h.qsy_kap_gt) ⟨by rw [Pm_one']; exact hy.1, ?_⟩
    rw [pq_one']; exact h1
  · obtain ⟨hu, hq⟩ := h.uqK_spec ⟨(not_le.1 h1).le, hy.2⟩
    have := h.q_mem_gammaK hu
    unfold pq at this
    rw [hq] at this
    rw [xLK, if_neg h1]
    exact this

/-- The right end of each slice lies on `Γ_{d*}`: on `C`, on `A`, or on `[A(ϰ), P⁺]`. -/
theorem right_mem_gammaK {y : ℝ} (hy : y ∈ Icc (-(1 / 2)) (1 / 2)) :
    !₂[xRK θ ε y, y] ∈ gammaK θ ε := by
  by_cases h1 : y ≤ Cy θ ε (kap θ ε)
  · obtain ⟨hu, hC⟩ := h.uCK_spec ⟨hy.1, h1⟩
    have := h.C_mem_gammaK hu
    unfold pC at this
    rw [hC] at this
    rw [xRK, if_pos h1]
    exact this
  · by_cases h2 : y ≤ Ay θ ε (kap θ ε)
    · have hy0 : Ay θ ε 0 ≤ y := by rw [← h.Cy_kap]; exact (not_le.1 h1).le
      obtain ⟨hu, hA⟩ := h.uAK_spec ⟨hy0, h2⟩
      have := h.A_mem_gammaK hu
      unfold pA at this
      rw [hA] at this
      rw [xRK, if_neg h1, if_pos h2]
      exact this
    · rw [h.xRK_line ⟨(not_le.1 h2).le, hy.2⟩]
      refine Or.inr (Or.inl (Or.inr ?_))
      refine mem_of_line (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        h.sin_eps_pos.ne'
        (by rw [pA_zero', pA_one']; exact h.onPlus_A) (by rw [Pp_zero', Pp_one']; ring)
        (by rw [pA_one', Pp_one']; exact h.Ay_kap_lt) ⟨?_, by rw [Pp_one']; exact hy.2⟩
      rw [pA_one']; exact (not_le.1 h2).le

/-- On the top line `y = ½` the body is the edge `[q(0), P⁺]`. -/
theorem top_mem_gammaK {x : ℝ} (hz : !₂[x, 1 / 2] ∈ bodyK θ ε) : !₂[x, 1 / 2] ∈ gammaK θ ε := by
  obtain ⟨-, -, h3, -, -, -, h7⟩ := h.fits_xy hz h.zero_mem
  unfold NQ at h3
  rw [qsy_zero, sub_self, mul_zero, zero_sub] at h3
  have hQ := h.Qy_neg' h.zero_mem
  have hx1 : qsx θ ε 0 ≤ x := by nlinarith
  unfold Nz at h7
  have hx2 : x ≤ 0 := by nlinarith [h.sin_eps_pos]
  refine Or.inr (Or.inr ?_)
  have hq : pq θ ε 0 = !₂[qsx θ ε 0, 1 / 2] := by rw [pq, qsy_zero]
  rw [segment_symm, hq]
  exact mem_of_horizontal (convex_segment _ _) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _) hx1 hx2

/-- For `t ∈ (0, ϰ]`, the outer wall at `C(t)` bounds the bottom line: `x ≤ C(t)₁`. -/
theorem bottom_le_Cx {x : ℝ} (hz : !₂[x, -(1 / 2)] ∈ bodyK θ ε) {t : ℝ}
    (ht : t ∈ Ioc 0 (kap θ ε)) : x ≤ Cx θ ε t := by
  have ht' : t ∈ Icc 0 (kap θ ε) := ⟨ht.1.le, ht.2⟩
  obtain ⟨-, h2, -⟩ := h.fits_xy hz ht'
  have hself := h.W2_C_self t
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, h.kap_lt, pi_pos])
  have hc : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, h.kap_lt]⟩
  have hCy : -(1 / 2) ≤ Cy θ ε t := by rw [← h.Cy_zero]; exact h.Cy_mono le_rfl ht'.1 ht'.2
  unfold W2 at h2 hself
  nlinarith

/-- On the bottom line `y = −½` the body is the edge `[P⁻, C(0)]`. -/
theorem bottom_mem_gammaK {x : ℝ} (hz : !₂[x, -(1 / 2)] ∈ bodyK θ ε) :
    !₂[x, -(1 / 2)] ∈ gammaK θ ε := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := h.fits_xy hz h.zero_mem
  unfold Nz at h6
  have hT := h.tan_half_mul'
  have hx1 : -tan (ε / 2) ≤ x := by
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith [h.sin_eps_pos]
  have hx2 : x ≤ Cx θ ε 0 := by
    have ht : Tendsto (Cx θ ε) (𝓝[>] 0) (𝓝 (Cx θ ε 0)) :=
      h.continuous_Cx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT h.kap_pos] with t ht'
    exact h.bottom_le_Cx hz ⟨ht'.1, ht'.2.le⟩
  refine Or.inr (Or.inl (Or.inl (Or.inr ?_)))
  have hC : pC θ ε 0 = !₂[Cx θ ε 0, -(1 / 2)] := by rw [pC, h.Cy_zero]
  rw [hC]
  exact mem_of_horizontal (convex_segment _ _) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _) hx1 hx2

/-- **Every boundary point of the body lies on `Γ_{d*}`.** -/
theorem frontier_bodyK_subset_gammaK : frontier (bodyK θ ε) ⊆ gammaK θ ε := by
  intro z hz
  have hcl : z ∈ bodyK θ ε := by
    rw [← h.isCompact_bodyK.isClosed.closure_eq]; exact hz.1
  have hint : z ∉ interior (bodyK θ ε) := hz.2
  have hz' : z = !₂[z 0, z 1] := by ext i; fin_cases i <;> simp
  rw [hz'] at hcl hint ⊢
  set x := z 0
  set y := z 1
  have hy := h.mem_stripK hcl
  rcases hy.1.eq_or_lt with hb | hb
  · rw [← hb] at hcl ⊢; exact h.bottom_mem_gammaK hcl
  rcases hy.2.eq_or_lt with ht | ht
  · rw [ht] at hcl ⊢; exact h.top_mem_gammaK hcl
  have hyo : y ∈ Ioo (-(1 / 2)) (1 / 2) := ⟨hb, ht⟩
  have hx : x ∈ Icc (xLK θ ε y) (xRK θ ε y) := by rw [← h.slice_eqK hyo]; exact hcl
  rcases hx.1.eq_or_lt with hl | hl
  · rw [← hl]; exact h.left_mem_gammaK hy
  rcases hx.2.eq_or_lt with hr | hr
  · rw [hr]; exact h.right_mem_gammaK hy
  exact absurd (mem_interior_of_four h.convex_bodyK (h.left_memK hy) (h.right_memK hy)
    h.Pp_mem h.Pm_mem hl hr ht hb) hint

/-- **The boundary of the body is exactly `Γ_{d*}`.** -/
theorem frontier_bodyK : frontier (bodyK θ ε) = gammaK θ ε :=
  Subset.antisymm h.frontier_bodyK_subset_gammaK h.gammaK_subset_frontier

end Std

/-- **Corollary 18.7.1** (attainment of the partial-rotation bound), with "`Γ_{d*}` bounds the
body" stated as the equality `frontier S = Γ_{d*}`. For `π/2 < θ < π` and `0 < ε < γ`, with
`ϰ = γ − ε`, the curve `Γ_{d*}` is the boundary of the convex body `S = conv Γ_{d*}`. The body
`S` is full in `U_ϰ`, its area is `Q*_II(θ, ε)`, and this is the maximum of `|S′|` over full
`S′ ∈ U_ϰ`. -/
theorem cor1871' {θ ε : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ) :
    Convex ℝ (bodyK θ ε) ∧ IsCompact (bodyK θ ε) ∧
      convexHull ℝ (gammaK θ ε) = bodyK θ ε ∧ frontier (bodyK θ ε) = gammaK θ ε ∧
      bodyK θ ε ∈ classU θ (π - θ - ε) ∧ IsFullU θ (π - θ - ε) (bodyK θ ε) ∧
      volume (bodyK θ ε) = ENNReal.ofReal (QstarII θ ε) ∧
      ∀ S ∈ classU θ (π - θ - ε), IsFullU θ (π - θ - ε) S → volume S ≤ volume (bodyK θ ε) := by
  obtain ⟨a, b, c, -, d, e, f, g⟩ := cor1871 h0 h1 hε0 hε1
  exact ⟨a, b, c, (⟨h0, h1, hε0, hε1⟩ : Std θ ε).frontier_bodyK, d, e, f, g⟩

end AngledSofa.Obtuse.Attain
