import SofaProof.Paper.Ch20_L2092
import SofaProof.Obtuse.PatternI.C2077Contact
import SofaProof.Obtuse.PatternI.C2073Geo
import SofaProof.Obtuse.PatternI.S1948Cap

/-!
# Corollary 20.7.6 (Regularity at both ends), as printed

**Corollary 20.7.6.** Under the hypotheses of this section the following hold.

* (a) `K` satisfies (X♮); it is a tight regular cap, the refined law and (20.6) hold a.e. on
  `[0, θ]`, and `F(0) = F(0+) = G(θ) = G(θ−) = c/s²`;
* (b) `V_R, V_L ∉ N(K)`. Equivalently, with `X_α(u)` the point where the inner `α`-wall at time
  `u` meets the floor, (F0) `X_α(u)₁ ≤ V_{R,1}` for `u ∈ (π − θ, θ)`, and the mirror statement;
  in particular `T_{R,1} ≤ V_{R,1}` and `T_{L,1} ≥ V_{L,1}`.

"The hypotheses of this section" (Section 20.7, continuing Section 20.6.2 and
Proposition 20.6.7): `π/2 < θ ≤ θc`, `K` is a maximizing cap with a generating set `S`
(compact, `S ⊆ K ∖ N(K)`, `h_S = h_K` on `J`, interval projection) such that neither `S` nor its
reflection admits the separation (20.8): `UnsepMax θ K S`. The approximating sequence of
Theorem 20.2.3 is supplied by Proposition 20.3.1.

Conventions: (X♮) is `H¹(Γ_K ∩ cl N(K)) = 0`; `c = cos θ`, `s = sin θ`; `F = armF θ K`,
`G = armG θ K`; the one-sided limits are `Tendsto` along `𝓝[>] 0` and `𝓝[<] θ`. `X_α(u)` is
`footAl θ K u` and `X_β(u)` is `footBe θ K u` (Section 19.1); the mirror of (F0) is
`X_β(u)₁ ≥ V_{L,1}` for `u ∈ (0, 2θ − π)` (the image of `(π − θ, θ)` under `u ↦ θ − u`). The floor
edge is `[V_L, V_R]` (`VL K`, `VR K`), and the top edge is `[T_L, T_R]` with
`T_{L,1} = topL K`, `T_{R,1} = topR K`.

## Proof

Part (a) is `C2076.cor2076_of` (tightness, regularity, refined law, (20.6), `F(0) = G(θ)`)
together with (X♮) from `C2076.xnat_of` (Proposition 20.6.7 and Theorem 20.7.5) and the
continuity of `F`, `G` on `[0, θ]` from the kinematics (19.5) (`C2076.kin195`), which gives the
one-sided limits.

Part (b) follows the printed proof. By Theorem 20.7.5 the face `e_K(α(0))` has length zero, so it
is `{V_R}` (Lemma 20.5.1); tightness then puts `V_R` outside the niche. For `u > π − θ`,
Lemma 20.6.1(b) and `ℓ_bot > 1/s` (Proposition 20.5.2) give `B_{V_R}(u) < 0`, so avoidance of
`W(u)` is `A_{V_R}(u) = (V_{R,1} − X_α(u)₁) sin(θ − u) ≥ 0`, which is (F0). Conversely, for
`0 ≤ u ≤ π − θ` the first support estimate of Lemma 20.6.1 at `t = 0` gives
`a(u) − V_R · u_α(u) ≤ sin u/s ≤ 1`, and at `u = θ` the top gives `A_{V_R}(θ) = 0`. For the last
claim, testing `a(u)` at `T_R ∈ K` gives `X_α(u)₁ ≥ T_{R,1} − (1 − cos(θ − u))/sin(θ − u)`, and
the correction tends to zero as `u ↑ θ` (the printed proof takes the limit
`X_α(u)₁ → T_{R,1}`; the lower bound suffices). Reflect for the left endpoint.

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20C2076.cor2076a`: **Corollary 20.7.6(a)**.
* `AngledSofa.Obtuse.PatternI.Ch20C2076.cor2076b`: **Corollary 20.7.6(b)**.
* `AngledSofa.Obtuse.PatternI.Ch20C2076.cor2076`: both parts.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
  AngledSofa.Obtuse.PatternI.C2076 Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## The proved named steps -/

open AngledSofa.Obtuse.Ch21T in
/-- Theorem 20.2.3, proved. -/
theorem thm2023_c : C2076.Thm2023 := rest.thm2023 Ch21.po'

open AngledSofa.Obtuse.Ch21T in
/-- Proposition 20.5.2, proved. -/
theorem prop2052_c : C2076.Prop2052 := rest.prop2052 Ch21.po'

open AngledSofa.Obtuse.Ch21T in
/-- Proposition 20.6.7, proved. -/
theorem prop2067_c : C2076.Prop2067 := rest.prop2067 Ch21.po'

/-- Theorem 20.7.5, proved (the same term as in `thm2088_closed`). -/
theorem thm2075_c : C2076.Thm2075 :=
  C2076.thm2075_of bounds1527 thm2023_c (C2076.prop2072_of' thm2023_c prop2052_c) C2076.lem2073
    (C2076.floor2075_of' thm2023_c prop2067_c) (C2076.survFloor2075_of thm2023_c prop2052_c)
    (C2076.disp2075_of thm2023_c prop2052_c prop2067_c) C2076.refl2075

/-! ## Part (a) -/

/-- **Corollary 20.7.6(a)** (regularity at both ends). Let `π/2 < θ ≤ θc` and let `K` be a
maximizing cap with an unseparated generating set `S`. Then `K` satisfies (X♮)
(`H¹(Γ_K ∩ cl N(K)) = 0`); it is a tight regular cap; the refined law and (20.6) hold a.e. on
`[0, θ]`; and `F(0) = F(0+) = G(θ) = G(θ−) = c/s²`. -/
theorem cor2076a {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) {K S : Set ℝ²} (hU : UnsepMax θ K S) :
    Measure.hausdorffMeasure 1 (GammaK θ K ∩ closure (nicheI θ K)) = 0 ∧
    IsTight θ K ∧ IsRegularCapI θ K ∧ RefinedLaw θ K ∧ Eq206 θ K ∧
    armF θ K 0 = cos θ / sin θ ^ 2 ∧
    Tendsto (armF θ K) (𝓝[>] 0) (𝓝 (cos θ / sin θ ^ 2)) ∧
    armG θ K θ = cos θ / sin θ ^ 2 ∧
    Tendsto (armG θ K) (𝓝[<] θ) (𝓝 (cos θ / sin θ ^ 2)) := by
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hseq := C2076.prop2031_of C2076.lem1223O θ h0 hc K hU.cap hU.area
  obtain ⟨hcap, hgr, -, hexp⟩ := thm2023_c θ h0 hc K hseq
  obtain ⟨-, -, hnull⟩ := prop2067_c θ h0 hc K S hU hseq
  obtain ⟨hα, hβ⟩ := thm2075_c θ h0 hc K S hU hseq
  have hX := C2076.xnat_of hcap hnull hα hβ
  have hH : Sec208Hyp θ K := C2076.thm2042b θ h0 hc K hcap hgr hexp hX
  obtain ⟨hFc, hGc, -⟩ := C2076.kin195 θ h0 hπ K hH.regular
  have hF : Tendsto (armF θ K) (𝓝[>] 0) (𝓝 (armF θ K 0)) :=
    (hFc 0 ⟨le_rfl, hθ0.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hθ0)
  have hG : Tendsto (armG θ K) (𝓝[<] θ) (𝓝 (armG θ K θ)) :=
    (hGc θ ⟨hθ0.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hθ0)
  rw [hH.F0] at hF
  rw [hH.Gθ] at hG
  exact ⟨hX, C2076.tight2062 hU, hH.regular, hH.law, hH.eq206, hH.F0, hF, hH.Gθ, hG⟩

/-! ## Part (b) -/

/-- A face of length zero is a single point. -/
theorem eq_of_mem_edge_of_length_zero {K : Set ℝ²} (hKc : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) {ψ : ℝ} (hl : edgeLength K ψ = 0) {p q : ℝ²} (hp : p ∈ edge K ψ)
    (hq : q ∈ edge K ψ) : p = q := by
  rw [edge_eq_segment hKc hne hcv] at hp hq
  have e : vtxP K ψ = vtxM K ψ := by
    have := vtxP_sub_vtxM K ψ
    rw [hl, zero_smul, sub_eq_zero] at this
    exact this
  rw [e, segment_same] at hp hq
  rw [mem_singleton_iff.1 hp, mem_singleton_iff.1 hq]

/-- If `d > 0`, then `d sin x ≤ 1 − cos x` fails for small `x > 0`. -/
theorem not_forall_sin_le {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : ∀ x ∈ Ioo 0 c, d * sin x ≤ 1 - cos x) : False := by
  set x := min (c / 2) (min 1 (d / 2)) with hx
  have hx0 : 0 < x := lt_min (by linarith) (lt_min one_pos (by linarith))
  have hxc : x < c := (min_le_left _ _).trans_lt (by linarith)
  have hx1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hxd : x ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := h x ⟨hx0, hxc⟩
  have h2 := one_sub_sq_div_two_le_cos (x := x)
  have h3 := sin_gt_sub_cube hx0
  have h4 : x ^ 3 / 6 ≤ x / 6 := by
    have : x ^ 3 ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)]
    linarith
  -- `d (x − x/6) < d sin x ≤ x²/2`, so `5d/6 < x/2 ≤ d/4`
  have h5 : d * (x - x / 6) < d * sin x := by
    have : x - x / 6 < sin x := by linarith
    exact mul_lt_mul_of_pos_left this hd
  nlinarith

/-- **Corollary 20.7.6(b)** (regularity at both ends). Let `π/2 < θ ≤ θc` and let `K` be a
maximizing cap with an unseparated generating set `S`. Then `V_R, V_L ∉ N(K)`. Equivalently,
(F0) `X_α(u)₁ ≤ V_{R,1}` for `u ∈ (π − θ, θ)`, and the mirror statement
`X_β(u)₁ ≥ V_{L,1}` for `u ∈ (0, 2θ − π)`. In particular `T_{R,1} ≤ V_{R,1}` and
`T_{L,1} ≥ V_{L,1}`. -/
theorem cor2076b {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) {K S : Set ℝ²} (hU : UnsepMax θ K S) :
    VR K ∉ nicheI θ K ∧ VL K ∉ nicheI θ K ∧
    (VR K ∉ nicheI θ K ↔ ∀ u ∈ Ioo (π - θ) θ, footAl θ K u 0 ≤ VR K 0) ∧
    (VL K ∉ nicheI θ K ↔ ∀ u ∈ Ioo 0 (2 * θ - π), VL K 0 ≤ footBe θ K u 0) ∧
    topR K ≤ VR K 0 ∧ VL K 0 ≤ topL K := by
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hπ
  have hseq := C2076.prop2031_of C2076.lem1223O θ h0 hc K hU.cap hU.area
  obtain ⟨hcap, hgr, -, -⟩ := thm2023_c θ h0 hc K hseq
  obtain ⟨hα0, hβθ⟩ := thm2075_c θ h0 hc K S hU hseq
  have hlen : 1 / sin θ < floorLen K := ((prop2052_c θ h0 hc).2.2 K hcap hgr hU.area).1
  have hneg : 1 - floorLen K * sin θ < 0 := by
    have := (div_lt_iff₀ hs).1 hlen
    linarith
  have hKc := hcap.isCompact
  have hKne := hcap.nonempty
  have hKcv := hcap.convex
  have hVRe : VR K ∈ edge K (al θ 0) := C2076.P2052.VR_edge h0 hπ hcap hgr
  have hVLe : VL K ∈ edge K (be θ) := C2076.P2052.VL_edge h0 hπ hcap hgr
  have hL61 := C2076.lem2061 θ h0 hc K hcap hgr
  have hVR0 : VR K 1 = 0 := by simp [VR]
  have hVL0 : VL K 1 = 0 := by simp [VL]
  have htop : supportFn K (π / 2) = 1 := hcap.supp_top
  have hP : ∀ r ∈ K, 0 ≤ r 1 ∧ r 1 ≤ 1 := fun r hr => hcap.subset hr
  -- the wall at `V_R` and `V_L`
  have hVRα : ∀ w, ⟪VR K, u (al θ w)⟫ = VR K 0 * sin (θ - w) := fun w => by
    rw [C2071.inner_u_al_coord, hVR0]; ring
  have hVLβ : ∀ w, ⟪VL K, u (be w)⟫ = -(VL K 0 * sin w) := fun w => by
    rw [C2071.inner_u_be_coord, hVL0]; ring
  have hfootA : ∀ w, sin (θ - w) ≠ 0 →
      footAl θ K w 0 * sin (θ - w) = supportFn K (al θ w) - 1 := fun w hw => by
    have := inner_footAl_u h0 hπ K w
    rw [C2071.inner_u_al_coord, footAl_one hw] at this
    linarith
  have hfootB : ∀ w, sin w ≠ 0 → -(footBe θ K w 0 * sin w) = supportFn K (be w) - 1 :=
    fun w hw => by
      have := inner_footBe_u h0 hπ K w
      rw [C2071.inner_u_be_coord, footBe_one hw] at this
      linarith
  -- membership in the niche through the two wall values
  have hmemN : ∀ z, z ∈ nicheI θ K ↔ ∃ w ∈ Icc 0 θ,
      ⟪z, u (al θ w)⟫ < supportFn K (al θ w) - 1 ∧ ⟪z, u (be w)⟫ < supportFn K (be w) - 1 := by
    intro z
    simp only [nicheI, wedgeS, mem_iUnion₂, mem_inter_iff, hpLt, mem_ofPred_eq, exists_prop]
  -- tightness: the end faces are singletons in `K ∖ N(K)`
  have hT := C2076.tight2062 hU
  have hVRN : VR K ∉ nicheI θ K := by
    obtain ⟨p, hp, hpe⟩ := hT (al θ 0) (al_mem_Jθ ⟨le_rfl, hθ0.le⟩)
    have hpE : p ∈ edge K (al θ 0) := ⟨hp.1, hpe⟩
    rw [← eq_of_mem_edge_of_length_zero hKc hKne hKcv hα0 hpE hVRe]
    exact hp.2
  have hVLN : VL K ∉ nicheI θ K := by
    obtain ⟨p, hp, hpe⟩ := hT (be θ) (be_mem_Jθ ⟨hθ0.le, le_rfl⟩)
    have hpE : p ∈ edge K (be θ) := ⟨hp.1, hpe⟩
    rw [← eq_of_mem_edge_of_length_zero hKc hKne hKcv hβθ hpE hVLe]
    exact hp.2
  -- (F0)
  have hF0 : VR K ∉ nicheI θ K ↔ ∀ w ∈ Ioo (π - θ) θ, footAl θ K w 0 ≤ VR K 0 := by
    constructor
    · intro hN w hw
      have hwI : w ∈ Icc 0 θ := ⟨by linarith [hw.1], hw.2.le⟩
      have hB := hL61.2.2.1 0 ⟨le_rfl, hθ0.le⟩ (VR K) hVRe w hwI (by linarith [hw.1])
      have hBlt : ⟪VR K, u (be w)⟫ < supportFn K (be w) - 1 := by
        unfold Bval at hB; linarith
      have hA : ¬ ⟪VR K, u (al θ w)⟫ < supportFn K (al θ w) - 1 := fun h =>
        hN ((hmemN _).2 ⟨w, hwI, h, hBlt⟩)
      push Not at hA
      have hsw : 0 < sin (θ - w) := sin_pos_of_pos_of_lt_pi (by linarith [hw.2])
        (by linarith [hw.1])
      rw [← hfootA w hsw.ne', hVRα] at hA
      exact le_of_mul_le_mul_right hA hsw
    · intro hF hN
      obtain ⟨w, hwI, hA, -⟩ := (hmemN _).1 hN
      rcases le_or_gt w (π - θ) with h1 | h1
      · -- the first support estimate of Lemma 20.6.1 at `t = 0`
        have hest := (hL61.1 0 ⟨le_rfl, hθ0⟩ (VR K) hVRe).1
        have hsw : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi hwI.1 (by linarith)
        have hsw1 : sin w ≤ sin θ := by
          rw [← sin_pi_sub θ]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hwI.1, pi_pos]) (by linarith) h1
        have hle : supportFn K (al θ w) ≤ ⟪VR K, u (al θ w)⟫ + 1 := by
          rw [supportFn_le_iff hKc hKne]
          intro r hr
          have h := hest r hr w hwI
          rw [inner_sub_left, hVR0, sub_zero, sub_zero, sub_zero] at h
          have hr1 := hP r hr
          have : r 1 * sin w / sin θ ≤ 1 := by
            rw [div_le_one hs]
            nlinarith
          linarith
        linarith
      rcases eq_or_lt_of_le hwI.2 with h2 | h2
      · -- `w = θ`: the top
        rw [h2, show al θ θ = π / 2 by simp only [al]; ring, htop, inner_u_pi_div_two, hVR0]
          at hA
        linarith
      · have hsw : 0 < sin (θ - w) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have h := hF w ⟨h1, h2⟩
        rw [← hfootA w hsw.ne', hVRα] at hA
        linarith [mul_le_mul_of_nonneg_right h hsw.le]
  -- the mirror of (F0)
  have hF0' : VL K ∉ nicheI θ K ↔ ∀ w ∈ Ioo 0 (2 * θ - π), VL K 0 ≤ footBe θ K w 0 := by
    constructor
    · intro hN w hw
      have hwI : w ∈ Icc 0 θ := ⟨hw.1.le, by linarith [hw.2]⟩
      have hA := hL61.2.2.2 θ ⟨hθ0.le, le_rfl⟩ (VL K) hVLe w hwI (by linarith [hw.2])
      have hAlt : ⟪VL K, u (al θ w)⟫ < supportFn K (al θ w) - 1 := by
        unfold Aval at hA; linarith
      have hB : ¬ ⟪VL K, u (be w)⟫ < supportFn K (be w) - 1 := fun h =>
        hN ((hmemN _).2 ⟨w, hwI, hAlt, h⟩)
      push Not at hB
      have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw.2])
      rw [← hfootB w hsw.ne', hVLβ] at hB
      nlinarith
    · intro hF hN
      obtain ⟨w, hwI, -, hB⟩ := (hmemN _).1 hN
      rcases le_or_gt (2 * θ - π) w with h1 | h1
      · -- the first support estimate of Lemma 20.6.1 at `t = θ`
        have hest := (hL61.2.1 θ ⟨hθ0, le_rfl⟩ (VL K) hVLe).1
        have hsw : 0 ≤ sin (θ - w) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hwI.2])
          (by linarith [hwI.1])
        have hsw1 : sin (θ - w) ≤ sin θ := by
          rw [← sin_pi_sub θ]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hwI.2, pi_pos]) (by linarith)
            (by linarith)
        have hle : supportFn K (be w) ≤ ⟪VL K, u (be w)⟫ + 1 := by
          rw [supportFn_le_iff hKc hKne]
          intro r hr
          have h := hest r hr w hwI
          rw [inner_sub_left, hVL0, sub_zero] at h
          have hr1 := hP r hr
          have : r 1 * sin (θ - w) / sin θ ≤ 1 := by
            rw [div_le_one hs]
            nlinarith
          linarith
        linarith
      rcases eq_or_lt_of_le hwI.1 with h2 | h2
      · -- `w = 0`: the top
        rw [← h2, show be 0 = π / 2 by simp only [be]; ring, htop, inner_u_pi_div_two, hVL0]
          at hB
        linarith
      · have hsw : 0 < sin w := sin_pos_of_pos_of_lt_pi h2 (by linarith [hwI.2])
        have h := hF w ⟨h2, h1⟩
        rw [← hfootB w hsw.ne', hVLβ] at hB
        nlinarith [mul_le_mul_of_nonneg_right h hsw.le]
  -- the top edge
  have hTR : topR K ≤ VR K 0 := by
    by_contra hcon
    push Not at hcon
    have hTm := C2076.L2073.topR_mem hcap
    refine not_forall_sin_le (d := topR K - VR K 0) (c := 2 * θ - π) (by linarith)
      (by linarith) fun x hx => ?_
    set w := θ - x with hw
    have hwI : w ∈ Ioo (π - θ) θ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hxw : θ - w = x := by rw [hw]; ring
    have h1 := hF0.1 hVRN w hwI
    have h2 := hfootA w (by rw [hxw]; exact hsx.ne')
    have h3 := le_supportFn hKc hTm (al θ w)
    rw [C2071.inner_u_al_coord, hxw] at h3
    rw [hxw] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    nlinarith [mul_le_mul_of_nonneg_right h1 hsx.le]
  have hTL : VL K 0 ≤ topL K := by
    by_contra hcon
    push Not at hcon
    have hTm := C2076.Ct2075.topL_mem hcap
    refine not_forall_sin_le (d := VL K 0 - topL K) (c := 2 * θ - π) (by linarith)
      (by linarith) fun x hx => ?_
    have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have h1 := hF0'.1 hVLN x hx
    have h2 := hfootB x hsx.ne'
    have h3 := le_supportFn hKc hTm (be x)
    rw [C2071.inner_u_be_coord] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    nlinarith [mul_le_mul_of_nonneg_right h1 hsx.le]
  exact ⟨hVRN, hVLN, hF0, hF0', hTR, hTL⟩

/-- **Corollary 20.7.6** (regularity at both ends), parts (a) and (b). -/
theorem cor2076 {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) {K S : Set ℝ²} (hU : UnsepMax θ K S) :
    (Measure.hausdorffMeasure 1 (GammaK θ K ∩ closure (nicheI θ K)) = 0 ∧
      IsTight θ K ∧ IsRegularCapI θ K ∧ RefinedLaw θ K ∧ Eq206 θ K ∧
      armF θ K 0 = cos θ / sin θ ^ 2 ∧
      Tendsto (armF θ K) (𝓝[>] 0) (𝓝 (cos θ / sin θ ^ 2)) ∧
      armG θ K θ = cos θ / sin θ ^ 2 ∧
      Tendsto (armG θ K) (𝓝[<] θ) (𝓝 (cos θ / sin θ ^ 2))) ∧
    (VR K ∉ nicheI θ K ∧ VL K ∉ nicheI θ K ∧
      (VR K ∉ nicheI θ K ↔ ∀ u ∈ Ioo (π - θ) θ, footAl θ K u 0 ≤ VR K 0) ∧
      (VL K ∉ nicheI θ K ↔ ∀ u ∈ Ioo 0 (2 * θ - π), VL K 0 ≤ footBe θ K u 0) ∧
      topR K ≤ VR K 0 ∧ VL K 0 ≤ topL K) :=
  ⟨cor2076a h0 hc hU, cor2076b h0 hc hU⟩

end AngledSofa.Obtuse.PatternI.Ch20C2076
