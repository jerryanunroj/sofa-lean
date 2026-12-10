import SofaProof.Obtuse.PatternI.C2076Lem2066

/-!
# Lemma 20.6.1 (two support estimates)

"(a) If `z ∈ e_K(α(t))`, `t < θ`, then `(r − z) · u_α(u) ≤ (r₂ − z₂) sin(u − t)/sin(θ − t)` for
all `r ∈ K`, `u ∈ [0, θ]`. Hence `A_z(u) ≥ 1 − z₂ sin(t − u)/sin(θ − t) > 0` for
`0 < u < t ≤ θ/2`. (b) If `z ∈ e_K(α(t))` and `u − t ≥ π − θ`, then `B_z(u) ≤ 1 − ℓ_bot s < 0`.
The mirror statements hold for the faces with normals `β(t)`."

The printed proof of (a): "Resolve the new normal along the supporting normal at `z` and the
vertical, `u_α(u) = sin(θ − u)/sin(θ − t) u_α(t) + sin(u − t)/sin(θ − t) e₂`. The first
coefficient is nonnegative and `(r − z) · u_α(t) ≤ 0`. For `u < t` the second coefficient is
negative, so we can bound `r₂` from below by zero. Taking the supremum over `r` gives the
estimate on `A_z`. It is strict in sign since `z₂ ≤ 1` and `sin(t − u) < sin t ≤ sin(θ − t)`
for `0 < u < t ≤ θ/2`." Part (b) is `L2066.bval_le` and `L2066.aval_le`.

## Main statements

* `L2061.support_al`, `L2061.support_be`: the support estimate of (a) and its mirror.
* `L2061.aval_ge`, `L2061.bval_ge`: the bounds on `A_z`, `B_z` of (a) and its mirror.
* `lem2061 : Lem2061`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace L2061

open L2066

variable {θ : ℝ} {K : Set ℝ²}

/-- **Lemma 20.6.1(a)**, the support estimate. -/
theorem support_al (hK : IsCapI θ K) (hπ : θ < π) {t : ℝ} (ht0 : 0 ≤ t) (htθ : t < θ) {z : ℝ²}
    (hz : z ∈ edge K (al θ t)) {r : ℝ²} (hr : r ∈ K) {w : ℝ} (hw : w ∈ Icc 0 θ) :
    ⟪r - z, u (al θ w)⟫ ≤ (r 1 - z 1) * sin (w - t) / sin (θ - t) := by
  have hz2 : ⟪z, u (al θ t)⟫ = supportFn K (al θ t) := hz.2
  have hrt := le_supportFn hK.isCompact hr (al θ t)
  have key := sin_mul_inner_u' (r - z) (al θ t) (π / 2) (al θ w)
  rw [show π / 2 - al θ t = θ - t by unfold al; ring, show π / 2 - al θ w = θ - w by unfold al; ring,
    show al θ w - al θ t = w - t by unfold al; ring, inner_top, PiLp.sub_apply] at key
  have hst : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : 0 ≤ sin (θ - w) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.2])
    (by linarith [hw.1])
  have h1 : sin (θ - w) * ⟪r - z, u (al θ t)⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsw (by rw [inner_sub_left]; linarith)
  rw [le_div_iff₀ hst]
  linarith

/-- **Lemma 20.6.1(a)**, the support estimate, mirror image. -/
theorem support_be (hK : IsCapI θ K) (hπ : θ < π) {t : ℝ} (ht0 : 0 < t) {z : ℝ²}
    (hz : z ∈ edge K (be t)) {r : ℝ²} (hr : r ∈ K) {w : ℝ} (hw : w ∈ Icc 0 θ) (htθ : t ≤ θ) :
    ⟪r - z, u (be w)⟫ ≤ (r 1 - z 1) * sin (t - w) / sin t := by
  have hz2 : ⟪z, u (be t)⟫ = supportFn K (be t) := hz.2
  have hrt := le_supportFn hK.isCompact hr (be t)
  have key := sin_mul_inner_u' (r - z) (π / 2) (be t) (be w)
  rw [show be t - π / 2 = t by unfold be; ring, show be t - be w = t - w by unfold be; ring,
    show be w - π / 2 = w by unfold be; ring, inner_top, PiLp.sub_apply] at key
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hsw : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi hw.1 (by linarith [hw.2])
  have h1 : sin w * ⟪r - z, u (be t)⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsw (by rw [inner_sub_left]; linarith)
  rw [le_div_iff₀ hst]
  linarith

/-- **Lemma 20.6.1(a)**: `A_z(u) ≥ 1 − z₂ sin(t − u)/sin(θ − t) > 0` for `0 < u < t ≤ θ/2`. -/
theorem aval_ge (hK : IsCapI θ K) (hπ : θ < π) {t : ℝ} {z : ℝ²} (hz : z ∈ edge K (al θ t))
    {w : ℝ} (hw0 : 0 < w) (hwt : w < t) (htθ : t ≤ θ / 2) :
    1 - z 1 * sin (t - w) / sin (θ - t) ≤ Aval θ K z w ∧
      0 < 1 - z 1 * sin (t - w) / sin (θ - t) := by
  have hθ : 0 < θ := by linarith
  obtain ⟨r, hr, hre⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ w)
  have hs := support_al hK hπ (by linarith) (by linarith) hz hr ⟨hw0.le, by linarith⟩
  have hst : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hr1 : 0 ≤ r 1 := (hK.subset hr).1
  have hz0 : 0 ≤ z 1 := (hK.subset hz.1).1
  have hz1 : z 1 ≤ 1 := (hK.subset hz.1).2
  have hneg : sin (w - t) = -sin (t - w) := by rw [← sin_neg, neg_sub]
  have hstw : 0 < sin (t - w) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : (r 1 - z 1) * sin (w - t) ≤ z 1 * sin (t - w) := by
    rw [hneg]; nlinarith [mul_nonneg hr1 hstw.le]
  have h2 : ⟪r - z, u (al θ w)⟫ ≤ z 1 * sin (t - w) / sin (θ - t) :=
    hs.trans (div_le_div_of_nonneg_right h1 hst.le)
  rw [inner_sub_left, hre] at h2
  refine ⟨by unfold Aval; linarith, ?_⟩
  have hlt : sin (t - w) < sin (θ - t) :=
    (sin_lt_sin_of_lt_of_le_pi_div_two (y := t) (by linarith [pi_pos]) (by linarith)
      (by linarith)).trans_le (sin_le_sin_aux (by linarith) (by linarith) (by linarith))
  have : z 1 * sin (t - w) / sin (θ - t) < 1 := by
    rw [div_lt_one hst]; nlinarith
  linarith

/-- **Lemma 20.6.1(a)**, mirror image: `B_z(u) ≥ 1 − z₂ sin(u − t)/sin t > 0` for
`θ/2 ≤ t < u < θ`. -/
theorem bval_ge (hK : IsCapI θ K) (hπ : θ < π) {t : ℝ} {z : ℝ²} (hz : z ∈ edge K (be t))
    {w : ℝ} (hwθ : w < θ) (hwt : t < w) (htθ : θ / 2 ≤ t) :
    1 - z 1 * sin (w - t) / sin t ≤ Bval K z w ∧ 0 < 1 - z 1 * sin (w - t) / sin t := by
  have hθ : 0 < θ := by linarith
  obtain ⟨r, hr, hre⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (be w)
  have hs := support_be hK hπ (by linarith) hz hr ⟨by linarith, hwθ.le⟩ (by linarith)
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hr1 : 0 ≤ r 1 := (hK.subset hr).1
  have hz0 : 0 ≤ z 1 := (hK.subset hz.1).1
  have hz1 : z 1 ≤ 1 := (hK.subset hz.1).2
  have hneg : sin (t - w) = -sin (w - t) := by rw [← sin_neg, neg_sub]
  have hstw : 0 < sin (w - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : (r 1 - z 1) * sin (t - w) ≤ z 1 * sin (w - t) := by
    rw [hneg]; nlinarith [mul_nonneg hr1 hstw.le]
  have h2 : ⟪r - z, u (be w)⟫ ≤ z 1 * sin (w - t) / sin t :=
    hs.trans (div_le_div_of_nonneg_right h1 hst.le)
  rw [inner_sub_left, hre] at h2
  refine ⟨by unfold Bval; linarith, ?_⟩
  have hlt : sin (w - t) < sin t := by
    rcases le_or_gt t (π / 2) with h | h
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
    · rw [← sin_pi_sub t]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
        (by linarith)
  have : z 1 * sin (w - t) / sin t < 1 := by
    rw [div_lt_one hst]; nlinarith
  linarith

theorem floorLen_nonneg (hK : IsCapI θ K) (hg : IsGrounded K) : 0 ≤ floorLen K := by
  have := P2052.sliceL_le hK.isCompact (P2052.VR_mem hK hg)
  unfold floorLen floorL
  linarith

end L2061

open L2061 L2066 in
/-- **Lemma 20.6.1** (two support estimates). -/
theorem lem2061 : Lem2061 := by
  intro θ h0 h1 K hK hg
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hlen := floorLen_nonneg hK hg
  refine ⟨fun t ht z hz => ⟨fun r hr w hw => support_al hK hπ ht.1 ht.2 hz hr hw,
      fun w hw0 hwt htθ => aval_ge hK hπ hz hw0 hwt htθ⟩,
    fun t ht z hz => ⟨fun r hr w hw => support_be hK hπ ht.1 hz hr hw ht.2,
      fun w hwθ hwt htθ => bval_ge hK hπ hz hwθ hwt htθ⟩, ?_, ?_⟩
  · intro t ht z hz w hw hwt
    rcases eq_or_lt_of_le ht.2 with e | htθ
    · subst e; linarith [hw.2, pi_pos]
    · exact bval_le hK hg hπ hlen ht.1 htθ hw.2 hwt hz
  · intro t ht z hz w hw hwt
    rcases eq_or_lt_of_le ht.1 with e | ht0
    · subst e; linarith [hw.1, pi_pos]
    · exact aval_le hK hg hπ hlen ht0 ht.2 hw.1 hwt hz

end AngledSofa.Obtuse.PatternI.C2076
