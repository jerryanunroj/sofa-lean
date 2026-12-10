import SofaProof.Obtuse.PatternI.C2076Prop2052
import SofaProof.Obtuse.PatternI.W2092Lim
import SofaProof.ThreePhase.ThetaC
import SofaProof.ThreePhase.G3Mono

/-!
# Lemma 20.6.6: a face crossing the niche separates the generating set

"Let `z*` be a point of the face in `W(u)`. Its ends `c^±` belong to `S` and avoid the wedge.
Thus the two affine functions `A, B` must have strictly opposite slopes along the face, one
cutting off each end. These slopes are `sin(u − t)` and `sin(θ + u − t)`. The possibility
`u > t` would require `u − t > π − θ`, but then `B < 0` on the whole face by Lemma 20.6.1(b).
Hence `0 < u < t`, and Lemma 20.6.1(a) gives `t > θ/2`. Here `A` decreases and `B` increases, so
`c⁻ ∈ R` and `c⁺ ∈ L`. [...] every `z ∈ S` satisfies
`λA(z) + µB(z) ≤ λA(z*) + µB(z*) < 0`."

We prove the parts of Lemma 20.6.1 that this argument uses (the first estimate of (a), in the
weak form `A_z(u) ≥ 0`, and (b)) together with their mirror images, and we show that both ends
of a face with normal interior to `J` lie in `S` ("contacts from either side converge to the
respective endpoints", Baek's Theorem 2.1.3). The reflected statement is reduced to the direct
separation for `reflectX S` through the identities `h_{rS}(φ) = h_S(π − φ)` and
`q_{rS}(u) · u_ν = q_S(θ − u) · u_{π − ν}`.

The case `u = 0` (allowed here, `w ∈ [0, θ]`) needs only `A_z(0) ≥ 0`, which the estimate of
Lemma 20.6.1(a) still gives.

## Main statements

* `L2066.vtxP_mem`, `L2066.vtxM_mem`: the ends of a face with normal interior to `J` lie in `S`.
* `L2066.aval_nonneg`, `L2066.bval_nonneg`: Lemma 20.6.1(a) and its mirror (weak form).
* `L2066.bval_le`, `L2066.aval_le`: Lemma 20.6.1(b) and its mirror.
* `L2066.sep_of`, `L2066.sep_reflect_of`: the separation (20.8) from a face point in the wedge.
* `lem2066 : Lem2066`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace L2066

variable {θ : ℝ} {K S : Set ℝ²}

/-! ## Elementary trigonometry -/

/-- `sin x ≤ sin y` for `0 ≤ x ≤ y ≤ π − x`. -/
theorem sin_le_sin_aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hs : x + y ≤ π) :
    sin x ≤ sin y := by
  have e := Real.sin_sub_sin y x
  have h1 : 0 ≤ sin ((y - x) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h2 : 0 ≤ cos ((y + x) / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  nlinarith [mul_nonneg h1 h2]

theorem sin_ge_sin_θ (hθ : θ ≤ π) {w : ℝ} (h1 : π - θ ≤ w) (h2 : w ≤ θ) : sin θ ≤ sin w := by
  rw [← sin_pi_sub θ]
  exact sin_le_sin_aux (by linarith) h1 (by linarith)

theorem cos_al (θ t : ℝ) : cos (al θ t) = sin (θ - t) := by
  rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub]

theorem sin_al (θ t : ℝ) : sin (al θ t) = cos (θ - t) := by
  rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]

theorem inner_al (θ t : ℝ) (p : ℝ²) : ⟪p, u (al θ t)⟫ = p 0 * sin (θ - t) + p 1 * cos (θ - t) := by
  rw [inner_u_decomp, cos_al, sin_al]

theorem inner_be (t : ℝ) (p : ℝ²) : ⟪p, u (be t)⟫ = -(p 0 * sin t) + p 1 * cos t := by
  rw [inner_u_decomp, be, cos_add_pi_div_two, sin_add_pi_div_two]; ring

theorem inner_top (p : ℝ²) : ⟪p, u (π / 2)⟫ = p 1 := by
  rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two]; ring

/-! ## The ends of a face lie in `S` -/

theorem edge_sub (hG : GenSet θ K S) {s : ℝ} (hs : s ∈ Jθ θ) : edge S s ⊆ edge K s := by
  intro p hp
  refine ⟨(hG.sub hp.1).1, ?_⟩
  have h : ⟪p, u s⟫ = supportFn S s := hp.2
  change ⟪p, u s⟫ = supportFn K s
  rw [h, hG.supp s hs]

/-- The upper end `v⁺_K(ν)` of a face with normal interior to `J` lies in `S`. -/
theorem vtxP_mem (hG : GenSet θ K S) {ν : ℝ} (h1 : π / 2 - θ < ν) (h2 : ν < π / 2 + θ) :
    vtxP K ν ∈ S := by
  have hSc := hG.compact
  choose f hf using fun s => edge_nonempty hSc hG.nonempty s
  have hev : ∀ᶠ s in 𝓝[>] ν, f s ∈ edge K s := by
    filter_upwards [Ioo_mem_nhdsGT h2] with s hs
    exact edge_sub hG ⟨by linarith [hs.1], hs.2.le⟩ (hf s)
  exact hSc.isClosed.mem_of_tendsto
    (tendsto_of_mem_edge_right hG.cap.isCompact hG.cap.nonempty ν hev)
    (Eventually.of_forall fun s => (hf s).1)

/-- The lower end `v⁻_K(ν)` of a face with normal interior to `J` lies in `S`. -/
theorem vtxM_mem (hG : GenSet θ K S) {ν : ℝ} (h1 : π / 2 - θ < ν) (h2 : ν < π / 2 + θ) :
    vtxM K ν ∈ S := by
  have hSc := hG.compact
  choose f hf using fun s => edge_nonempty hSc hG.nonempty s
  have hev : ∀ᶠ s in 𝓝[<] ν, f s ∈ edge K s := by
    filter_upwards [Ioo_mem_nhdsLT h1] with s hs
    exact edge_sub hG ⟨hs.1.le, by linarith [hs.2]⟩ (hf s)
  exact hSc.isClosed.mem_of_tendsto
    (tendsto_of_mem_edge_left hG.cap.isCompact hG.cap.nonempty ν hev)
    (Eventually.of_forall fun s => (hf s).1)

/-- Along a face, `p · u_ψ` is affine in the face coordinate `p · v_ν` with slope
`sin(ψ − ν)`. -/
theorem inner_face {ν : ℝ} {p : ℝ²} (hp : p ∈ edge K ν) (ψ : ℝ) :
    ⟪p, u ψ⟫ = supportFn K ν * cos (ψ - ν) + ⟪p, v ν⟫ * sin (ψ - ν) := by
  conv_lhs => rw [eq_of_mem_edge hp]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_u_u_cos, inner_v_u_sin]

/-! ## Lemma 20.6.1 -/

/-- **Lemma 20.6.1(a)**, weak form: if `z ∈ e_K(α(t))` and `0 ≤ u < t ≤ θ/2`, then
`A_z(u) ≥ 0`. -/
theorem aval_nonneg (hK : IsCapI θ K) (hπ : θ < π) {t w : ℝ} (htθ : t ≤ θ / 2) (hw0 : 0 ≤ w)
    (hwt : w < t) {z : ℝ²} (hz : z ∈ edge K (al θ t)) : 0 ≤ Aval θ K z w := by
  obtain ⟨r, hr, hre⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (al θ w)
  have hz2 : ⟪z, u (al θ t)⟫ = supportFn K (al θ t) := hz.2
  have hrt := le_supportFn hK.isCompact hr (al θ t)
  have key := sin_mul_inner_u' (r - z) (al θ t) (π / 2) (al θ w)
  rw [show π / 2 - al θ t = θ - t by unfold al; ring, show π / 2 - al θ w = θ - w by unfold al; ring,
    show al θ w - al θ t = w - t by unfold al; ring, inner_top, inner_sub_left, inner_sub_left,
    hre, hz2, PiLp.sub_apply] at key
  have hr1 : 0 ≤ r 1 := (hK.subset hr).1
  have hz1 : z 1 ≤ 1 := (hK.subset hz.1).2
  have hz0 : 0 ≤ z 1 := (hK.subset hz.1).1
  have hst : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : 0 ≤ sin (θ - w) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hswt : sin (w - t) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hle : sin (t - w) ≤ sin (θ - t) := sin_le_sin_aux (by linarith) (by linarith) (by linarith)
  have hneg : sin (w - t) = -sin (t - w) := by rw [← sin_neg, neg_sub]
  have h1 : sin (θ - w) * (supportFn K (al θ t) - supportFn K (al θ t)) = 0 := by ring
  have h2 : sin (θ - t) * (supportFn K (al θ w) - ⟪z, u (al θ w)⟫) ≤ sin (θ - t) := by
    have a1 : sin (w - t) * (r 1 - z 1) ≤ sin (t - w) * z 1 := by
      rw [hneg]; nlinarith [mul_nonneg (le_of_lt (neg_pos.2 hswt)) hr1]
    have a2 : sin (t - w) * z 1 ≤ sin (t - w) := by
      have : 0 ≤ sin (t - w) := by rw [hneg] at hswt; linarith
      nlinarith
    have a3 : sin (θ - w) * (⟪r, u (al θ t)⟫ - supportFn K (al θ t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsw (by linarith)
    linarith
  have h3 : supportFn K (al θ w) - ⟪z, u (al θ w)⟫ ≤ 1 := by
    by_contra h; push_neg at h; nlinarith
  unfold Aval; linarith

/-- **Lemma 20.6.1(a)**, mirror image, weak form: if `z ∈ e_K(β(t))` and `θ/2 ≤ t < u ≤ θ`,
then `B_z(u) ≥ 0`. -/
theorem bval_nonneg (hK : IsCapI θ K) (hπ : θ < π) {t w : ℝ} (htθ : θ / 2 ≤ t) (hwθ : w ≤ θ)
    (hwt : t < w) {z : ℝ²} (hz : z ∈ edge K (be t)) : 0 ≤ Bval K z w := by
  obtain ⟨r, hr, hre⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (be w)
  have hz2 : ⟪z, u (be t)⟫ = supportFn K (be t) := hz.2
  have hrt := le_supportFn hK.isCompact hr (be t)
  have key := sin_mul_inner_u' (r - z) (π / 2) (be t) (be w)
  rw [show be t - π / 2 = t by unfold be; ring, show be t - be w = t - w by unfold be; ring,
    show be w - π / 2 = w by unfold be; ring, inner_top, inner_sub_left, inner_sub_left,
    hre, hz2, PiLp.sub_apply] at key
  have hr1 : 0 ≤ r 1 := (hK.subset hr).1
  have hz1 : z 1 ≤ 1 := (hK.subset hz.1).2
  have ht0 : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hswt : sin (t - w) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hle : sin (w - t) ≤ sin t := sin_le_sin_aux (by linarith) (by linarith) (by linarith)
  have hneg : sin (t - w) = -sin (w - t) := by rw [← sin_neg, neg_sub]
  have h2 : sin t * (supportFn K (be w) - ⟪z, u (be w)⟫) ≤ sin t := by
    have a1 : sin (t - w) * (r 1 - z 1) ≤ sin (w - t) * z 1 := by
      rw [hneg]; nlinarith [mul_nonneg (le_of_lt (neg_pos.2 hswt)) hr1]
    have a2 : sin (w - t) * z 1 ≤ sin (w - t) := by
      have : 0 ≤ sin (w - t) := by rw [hneg] at hswt; linarith
      nlinarith
    have a3 : sin w * (⟪r, u (be t)⟫ - supportFn K (be t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsw (by linarith)
    linarith
  have h3 : supportFn K (be w) - ⟪z, u (be w)⟫ ≤ 1 := by
    by_contra h; push_neg at h; nlinarith
  unfold Bval; linarith

/-- **Lemma 20.6.1(b)**: if `z ∈ e_K(α(t))`, `0 < t < θ`, `u ≤ θ` and `u − t ≥ π − θ`, then
`B_z(u) ≤ 1 − ℓ_bot s`. -/
theorem bval_le (hK : IsCapI θ K) (hg : IsGrounded K) (hπ : θ < π) (hlen : 0 ≤ floorLen K)
    {t w : ℝ} (ht0 : 0 ≤ t) (htθ : t < θ) (hwθ : w ≤ θ) (hwt : π - θ ≤ w - t) {z : ℝ²}
    (hz : z ∈ edge K (al θ t)) : Bval K z w ≤ 1 - floorLen K * sin θ := by
  have hz2 : ⟪z, u (al θ t)⟫ = supportFn K (al θ t) := hz.2
  have hVR := le_supportFn hK.isCompact (P2052.VR_mem hK hg) (al θ t)
  have hVL := le_supportFn hK.isCompact (P2052.VL_mem hK hg) (be w)
  rw [← hz2, inner_al, inner_al] at hVR
  rw [inner_be] at hVL
  simp only [VR, VL] at hVR hVL
  simp at hVR hVL
  have hz1 : 0 ≤ z 1 := (hK.subset hz.1).1
  have hst : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hwθ' : sin θ ≤ sin w := sin_ge_sin_θ hπ.le (by linarith) hwθ
  have hsum : sin (θ - t + w) ≤ 0 := by
    have : sin (θ - t + w - π) ≥ 0 :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at this; linarith
  have e := sin_add (θ - t) w
  have k1 : z 1 * sin (θ - t + w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz1 hsum
  have k3 := mul_le_mul_of_nonneg_left hVR hsw
  have k4 : 0 ≤ floorLen K * (sin w - sin θ) := mul_nonneg hlen (by linarith)
  have k5 : 0 ≤ sin (θ - t) * (z 0 * sin w - z 1 * cos w - floorR K * sin w) := by
    rw [e] at k1; nlinarith
  have k6 : 0 ≤ z 0 * sin w - z 1 * cos w - floorR K * sin w :=
    (mul_nonneg_iff_of_pos_left hst).1 k5
  unfold Bval floorLen at *
  rw [inner_be]
  nlinarith

/-- **Lemma 20.6.1(b)**, mirror image: if `z ∈ e_K(β(t))`, `0 < t < θ`, `0 ≤ u` and
`t − u ≥ π − θ`, then `A_z(u) ≤ 1 − ℓ_bot s`. -/
theorem aval_le (hK : IsCapI θ K) (hg : IsGrounded K) (hπ : θ < π) (hlen : 0 ≤ floorLen K)
    {t w : ℝ} (ht0 : 0 < t) (htθ : t ≤ θ) (hw0 : 0 ≤ w) (hwt : π - θ ≤ t - w) {z : ℝ²}
    (hz : z ∈ edge K (be t)) : Aval θ K z w ≤ 1 - floorLen K * sin θ := by
  have hz2 : ⟪z, u (be t)⟫ = supportFn K (be t) := hz.2
  have hVL := le_supportFn hK.isCompact (P2052.VL_mem hK hg) (be t)
  have hVR := le_supportFn hK.isCompact (P2052.VR_mem hK hg) (al θ w)
  rw [← hz2, inner_be, inner_be] at hVL
  rw [inner_al] at hVR
  simp only [VR, VL] at hVR hVL
  simp at hVR hVL
  have hz1 : 0 ≤ z 1 := (hK.subset hz.1).1
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hsw : 0 ≤ sin (θ - w) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hwθ' : sin θ ≤ sin (θ - w) := sin_ge_sin_θ hπ.le (by linarith) (by linarith)
  have hsum : sin (θ - w + t) ≤ 0 := by
    have : sin (θ - w + t - π) ≥ 0 :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at this; linarith
  have e := sin_add (θ - w) t
  have k1 : z 1 * sin (θ - w + t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz1 hsum
  have k3 := mul_le_mul_of_nonneg_left hVL hsw
  have k4 : 0 ≤ floorLen K * (sin (θ - w) - sin θ) := mul_nonneg hlen (by linarith)
  have k5 : 0 ≤ sin t * (floorL K * sin (θ - w) - z 0 * sin (θ - w) - z 1 * cos (θ - w)) := by
    rw [e] at k1; nlinarith
  have k6 : 0 ≤ floorL K * sin (θ - w) - z 0 * sin (θ - w) - z 1 * cos (θ - w) :=
    (mul_nonneg_iff_of_pos_left hst).1 k5
  unfold Aval floorLen at *
  rw [inner_al]
  nlinarith

/-! ## The separation (20.8) -/

/-- **The separation (20.8)** from two contacts `c₁ ∈ R`, `c₂ ∈ L` on a common supporting line
`ℓ_S(ν)` that also passes through a point `z` of the open wedge `W_S(u)`. -/
theorem sep_of (hSc : IsCompact S) (h0 : 0 < θ) (hπ : θ < π) {w ν : ℝ} (hw : w ∈ Icc 0 θ)
    (hν0 : 0 < ν) (hν1 : ν < π / 2) (hνa : al θ w < ν) (hνb : ν < be w) {c₁ c₂ z : ℝ²}
    (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (e₁ : ⟪c₁, u ν⟫ = supportFn S ν)
    (e₂ : ⟪c₂, u ν⟫ = supportFn S ν) (ez : ⟪z, u ν⟫ = supportFn S ν)
    (hA₁ : supportFn S (al θ w) - 1 ≤ ⟪c₁, u (al θ w)⟫)
    (hB₂ : supportFn S (be w) - 1 ≤ ⟪c₂, u (be w)⟫)
    (hAz : ⟪z, u (al θ w)⟫ < supportFn S (al θ w) - 1)
    (hBz : ⟪z, u (be w)⟫ < supportFn S (be w) - 1) : Separation θ S := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    linarith
  set q := innerC θ S w with hq
  have hq1 : ⟪q, u (al θ w)⟫ = supportFn S (al θ w) - 1 := inner_innerC_u_al hs.ne' hc S w
  have hq2 : ⟪q, u (be w)⟫ = supportFn S (be w) - 1 := inner_innerC_u_be hs.ne' hc S w
  set R := S ∩ {z | 0 ≤ ⟪z - q, u (al θ w)⟫} with hR
  set L := S ∩ {z | 0 ≤ ⟪z - q, u (be w)⟫} with hL
  have hRc : IsCompact R := hSc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hLc : IsCompact L := hSc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hc₁R : c₁ ∈ R := ⟨hc₁, by change 0 ≤ ⟪c₁ - q, _⟫; rw [inner_sub_left]; linarith⟩
  have hc₂L : c₂ ∈ L := ⟨hc₂, by change 0 ≤ ⟪c₂ - q, _⟫; rw [inner_sub_left]; linarith⟩
  have hRs : supportFn R ν = supportFn S ν :=
    le_antisymm (supportFn_mono hSc ⟨c₁, hc₁R⟩ inter_subset_left ν)
      (e₁ ▸ le_supportFn hRc hc₁R ν)
  have hLs : supportFn L ν = supportFn S ν :=
    le_antisymm (supportFn_mono hSc ⟨c₂, hc₂L⟩ inter_subset_left ν)
      (e₂ ▸ le_supportFn hLc hc₂L ν)
  have key := sin_mul_inner_u' (z - q) (al θ w) (be w) ν
  rw [show be w - al θ w = θ by unfold be al; ring, inner_sub_left, inner_sub_left,
    inner_sub_left] at key
  have hs1 : 0 < sin (be w - ν) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by unfold be al at *; linarith)
  have hs2 : 0 < sin (ν - al θ w) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by unfold be al at *; linarith)
  have hlt : supportFn S ν < ⟪q, u ν⟫ := by
    have k1 : sin θ * (⟪z, u ν⟫ - ⟪q, u ν⟫) < 0 := by
      rw [key]
      have := mul_pos hs1 (by linarith : 0 < ⟪q, u (al θ w)⟫ - ⟪z, u (al θ w)⟫)
      have := mul_pos hs2 (by linarith : 0 < ⟪q, u (be w)⟫ - ⟪z, u (be w)⟫)
      nlinarith
    have : ⟪z, u ν⟫ - ⟪q, u ν⟫ < 0 := by
      by_contra h; push_neg at h; nlinarith
    linarith
  exact ⟨w, hw, ν, ⟨c₁, hc₁R⟩, ⟨c₂, hc₂L⟩, hν0, hν1, hνa, hνb, hRs, hLs, hlt⟩

theorem inner_refl (c : ℝ²) (ψ : ℝ) : ⟪(!₂[-c 0, c 1] : ℝ²), u ψ⟫ = ⟪c, u (π - ψ)⟫ := by
  rw [inner_u_decomp, inner_u_decomp, cos_pi_sub, sin_pi_sub]
  simp

/-- **The reflected separation**: the data of `sep_of` around a normal `ν ∈ (π/2, π)` give the
separation (20.8) for the reflection of `S`. -/
theorem sep_reflect_of (hSc : IsCompact S) (h0 : 0 < θ) (hπ : θ < π) {w ν : ℝ}
    (hw : w ∈ Icc 0 θ) (hν0 : π / 2 < ν) (hν1 : ν < π) (hνa : al θ w < ν) (hνb : ν < be w)
    {c₁ c₂ z : ℝ²} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (e₁ : ⟪c₁, u ν⟫ = supportFn S ν)
    (e₂ : ⟪c₂, u ν⟫ = supportFn S ν) (ez : ⟪z, u ν⟫ = supportFn S ν)
    (hB₁ : supportFn S (be w) - 1 ≤ ⟪c₁, u (be w)⟫)
    (hA₂ : supportFn S (al θ w) - 1 ≤ ⟪c₂, u (al θ w)⟫)
    (hAz : ⟪z, u (al θ w)⟫ < supportFn S (al θ w) - 1)
    (hBz : ⟪z, u (be w)⟫ < supportFn S (be w) - 1) : Separation θ (reflectX S) := by
  have hcomp : IsCompact (reflectX S) := hSc.image (by fun_prop)
  have hsupp := supportFn_reflectX S
  have ea : π - al θ (θ - w) = be w := by unfold al be; ring
  have eb : π - be (θ - w) = al θ w := by unfold al be; ring
  have mem : ∀ c ∈ S, (!₂[-c 0, c 1] : ℝ²) ∈ reflectX S := fun c hc => ⟨c, hc, rfl⟩
  refine sep_of hcomp h0 hπ (w := θ - w) (ν := π - ν) (z := !₂[-z 0, z 1]) ⟨by linarith [hw.2], by linarith [hw.1]⟩
    (by linarith) (by linarith) (by unfold al be at *; linarith) (by unfold al be at *; linarith)
    (mem c₁ hc₁) (mem c₂ hc₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [inner_refl, hsupp, ea, eb, sub_sub_cancel]
  · exact e₁
  · exact e₂
  · exact ez
  · exact hB₁
  · exact hA₂
  · exact hBz
  · exact hAz

/-! ## The sign pattern along a face -/

theorem neg_of {A d s : ℝ} (h : 0 ≤ A + d * s) (hA : A < 0) (hd : d ≤ 0) : s < 0 := by
  by_contra h'; push_neg at h'; nlinarith [mul_nonpos_of_nonpos_of_nonneg hd h']

theorem pos_of {A d s : ℝ} (h : 0 ≤ A + d * s) (hA : A < 0) (hd : 0 ≤ d) : 0 < s := by
  by_contra h'; push_neg at h'; nlinarith [mul_nonpos_of_nonneg_of_nonpos hd h']

/-- The ends of a face avoiding the wedge force strictly opposite slopes of `A` and `B`. -/
theorem ends {A B dM dP sA sB : ℝ} (hA : A < 0) (hB : B < 0) (hM : dM ≤ 0) (hP : 0 ≤ dP)
    (hcM : 0 ≤ A + dM * sA ∨ 0 ≤ B + dM * sB) (hcP : 0 ≤ A + dP * sA ∨ 0 ≤ B + dP * sB) :
    (sA < 0 ∧ 0 < sB ∧ 0 ≤ A + dM * sA ∧ 0 ≤ B + dP * sB) ∨
      (sB < 0 ∧ 0 < sA ∧ 0 ≤ B + dM * sB ∧ 0 ≤ A + dP * sA) := by
  rcases hcM with h1 | h1 <;> rcases hcP with h2 | h2
  · exact absurd (pos_of h2 hA hP) (neg_of h1 hA hM).le.not_gt
  · exact Or.inl ⟨neg_of h1 hA hM, pos_of h2 hB hP, h1, h2⟩
  · exact Or.inr ⟨neg_of h1 hB hM, pos_of h2 hA hP, h1, h2⟩
  · exact absurd (pos_of h2 hB hP) (neg_of h1 hB hM).le.not_gt

/-! ## The two cases of Lemma 20.6.6 -/

theorem not_mem_wedge (hG : GenSet θ K S) {w : ℝ} (hw : w ∈ Icc 0 θ) {c : ℝ²} (hc : c ∈ S) :
    supportFn K (al θ w) - 1 ≤ ⟪c, u (al θ w)⟫ ∨ supportFn K (be w) - 1 ≤ ⟪c, u (be w)⟫ := by
  by_contra h
  push_neg at h
  exact (hG.sub hc).2 (mem_iUnion₂.2 ⟨w, hw, h.1, h.2⟩)

/-- **Lemma 20.6.6**, the face `e_K(α(t))`. -/
theorem sep_al (h0 : π / 2 < θ) (hπ : θ < π) (hG : GenSet θ K S) (hg : IsGrounded K)
    (hlen : 1 / sin θ < floorLen K) {t w : ℝ} (ht : t ∈ Ioo 0 θ) (hw : w ∈ Icc 0 θ) {z : ℝ²}
    (hz : z ∈ edge K (al θ t)) (hzW : z ∈ wedgeS θ K w) : Separation θ S := by
  have ht0 := ht.1; have ht1 := ht.2; have hw0 := hw.1; have hw1 := hw.2
  have hK := hG.cap
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hlen1 : 1 < floorLen K * sin θ := by
    rw [div_lt_iff₀ hs] at hlen; linarith
  have hlen0 : 0 ≤ floorLen K := by
    by_contra h; push_neg at h; nlinarith
  set ν := al θ t with hν
  have hν1 : π / 2 - θ < ν := by rw [hν]; unfold al; linarith [ht.1]
  have hν2 : ν < π / 2 + θ := by rw [hν]; unfold al; linarith [ht.2]
  have hνJ : ν ∈ Jθ θ := ⟨hν1.le, hν2.le⟩
  have hαJ : al θ w ∈ Jθ θ := ⟨by unfold al; linarith [hw.1], by unfold al; linarith [hw.2]⟩
  have hβJ : be w ∈ Jθ θ := ⟨by unfold be; linarith [hw.1], by unfold be; linarith [hw.2]⟩
  have hcP := vtxP_mem hG hν1 hν2
  have hcM := vtxM_mem hG hν1 hν2
  have heP := vtxP_mem_edge hK.isCompact hK.nonempty ν
  have heM := vtxM_mem_edge hK.isCompact hK.nonempty ν
  have hzA : ⟪z, u (al θ w)⟫ < supportFn K (al θ w) - 1 := hzW.1
  have hzB : ⟪z, u (be w)⟫ < supportFn K (be w) - 1 := hzW.2
  have fz := inner_face hz
  have fP := inner_face heP
  have fM := inner_face heM
  rw [inner_vtxP_v] at fP
  rw [inner_vtxM_v] at fM
  have hxM := edgeMin_le_inner_v hK.isCompact hz
  have hxP := inner_v_le_edgeMax hK.isCompact hz
  have face : ∀ c x, (∀ ψ, ⟪c, u ψ⟫ = supportFn K ν * cos (ψ - ν) + x * sin (ψ - ν)) → ∀ ψ,
      ⟪c, u ψ⟫ = ⟪z, u ψ⟫ + (x - ⟪z, v ν⟫) * sin (ψ - ν) := by
    intro c x hc ψ; rw [hc, fz]; ring
  have gP := face _ _ fP
  have gM := face _ _ fM
  have cases := ends (A := ⟪z, u (al θ w)⟫ - (supportFn K (al θ w) - 1))
    (B := ⟪z, u (be w)⟫ - (supportFn K (be w) - 1)) (sA := sin (al θ w - ν))
    (sB := sin (be w - ν)) (by linarith) (by linarith) (by linarith : edgeMin K ν - ⟪z, v ν⟫ ≤ 0)
    (by linarith : 0 ≤ edgeMax K ν - ⟪z, v ν⟫)
    (by rcases not_mem_wedge hG hw hcM with h | h
        · left; rw [gM] at h; linarith
        · right; rw [gM] at h; linarith)
    (by rcases not_mem_wedge hG hw hcP with h | h
        · left; rw [gP] at h; linarith
        · right; rw [gP] at h; linarith)
  have eA : al θ w - ν = w - t := by rw [hν]; unfold al; ring
  have eB : be w - ν = w - t + (π - (π - θ)) := by rw [hν]; unfold al be; ring
  rw [eA] at cases
  rcases cases with ⟨hsA, -, hAM, hBP⟩ | ⟨hsB, hsA, hBM, -⟩
  · -- the separating case: `w < t`, `t > θ/2`
    have hwt : w < t := by
      by_contra h; push_neg at h
      have : 0 ≤ sin (w - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [ht.2, hw.1, pi_pos])
      linarith
    have htθ : θ / 2 < t := by
      by_contra h; push_neg at h
      have := aval_nonneg hK hπ h hw.1 hwt hz
      unfold Aval at this; linarith
    refine sep_of hG.compact (by linarith [pi_pos]) hπ hw (ν := ν) (z := z) ?_ ?_ ?_ ?_ hcM hcP ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    · rw [hν]; unfold al; linarith
    · rw [hν]; unfold al; linarith [ht.2]
    · rw [hν]; unfold al; linarith
    · rw [hν]; unfold al be; linarith [ht.2, hw.1]
    · rw [hG.supp ν hνJ]; exact heM.2
    · rw [hG.supp ν hνJ]; exact heP.2
    · rw [hG.supp ν hνJ]; exact hz.2
    · rw [hG.supp _ hαJ, gM, eA]; linarith
    · rw [hG.supp _ hβJ, gP]; linarith
    · rw [hG.supp _ hαJ]; exact hzA
    · rw [hG.supp _ hβJ]; exact hzB
  · -- the excluded case `u − t > π − θ`
    exfalso
    have hwt : t < w := by
      by_contra h; push_neg at h
      have : sin (w - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [ht.1, hw.2, pi_pos])
      linarith
    have hwt' : π - θ ≤ w - t := by
      by_contra h; push_neg at h
      have : 0 ≤ sin (be w - ν) := sin_nonneg_of_nonneg_of_le_pi
        (by rw [hν]; unfold al be; linarith [ht.2, hw.1]) (by rw [hν]; unfold al be; linarith)
      linarith
    have := bval_le hK hg hπ hlen0 ht.1.le ht.2 hw.2 hwt' heM
    have := gM (be w)
    unfold Bval at *
    linarith

/-- **Lemma 20.6.6**, the reflected statement: the face `e_K(β(t))`. -/
theorem sep_be (h0 : π / 2 < θ) (hπ : θ < π) (hG : GenSet θ K S) (hg : IsGrounded K)
    (hlen : 1 / sin θ < floorLen K) {t w : ℝ} (ht : t ∈ Ioo 0 θ) (hw : w ∈ Icc 0 θ) {z : ℝ²}
    (hz : z ∈ edge K (be t)) (hzW : z ∈ wedgeS θ K w) : Separation θ (reflectX S) := by
  have ht0 := ht.1; have ht1 := ht.2; have hw0 := hw.1; have hw1 := hw.2
  have hK := hG.cap
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hlen1 : 1 < floorLen K * sin θ := by
    rw [div_lt_iff₀ hs] at hlen; linarith
  have hlen0 : 0 ≤ floorLen K := by
    by_contra h; push_neg at h; nlinarith
  set ν := be t with hν
  have hν1 : π / 2 - θ < ν := by rw [hν]; unfold be; linarith [ht.1]
  have hν2 : ν < π / 2 + θ := by rw [hν]; unfold be; linarith [ht.2]
  have hνJ : ν ∈ Jθ θ := ⟨hν1.le, hν2.le⟩
  have hαJ : al θ w ∈ Jθ θ := ⟨by unfold al; linarith [hw.1], by unfold al; linarith [hw.2]⟩
  have hβJ : be w ∈ Jθ θ := ⟨by unfold be; linarith [hw.1], by unfold be; linarith [hw.2]⟩
  have hcP := vtxP_mem hG hν1 hν2
  have hcM := vtxM_mem hG hν1 hν2
  have heP := vtxP_mem_edge hK.isCompact hK.nonempty ν
  have heM := vtxM_mem_edge hK.isCompact hK.nonempty ν
  have hzA : ⟪z, u (al θ w)⟫ < supportFn K (al θ w) - 1 := hzW.1
  have hzB : ⟪z, u (be w)⟫ < supportFn K (be w) - 1 := hzW.2
  have fz := inner_face hz
  have fP := inner_face heP
  have fM := inner_face heM
  rw [inner_vtxP_v] at fP
  rw [inner_vtxM_v] at fM
  have hxM := edgeMin_le_inner_v hK.isCompact hz
  have hxP := inner_v_le_edgeMax hK.isCompact hz
  have face : ∀ c x, (∀ ψ, ⟪c, u ψ⟫ = supportFn K ν * cos (ψ - ν) + x * sin (ψ - ν)) → ∀ ψ,
      ⟪c, u ψ⟫ = ⟪z, u ψ⟫ + (x - ⟪z, v ν⟫) * sin (ψ - ν) := by
    intro c x hc ψ; rw [hc, fz]; ring
  have gP := face _ _ fP
  have gM := face _ _ fM
  -- exchange the roles of the two walls
  have cases := ends (A := ⟪z, u (be w)⟫ - (supportFn K (be w) - 1))
    (B := ⟪z, u (al θ w)⟫ - (supportFn K (al θ w) - 1)) (sA := sin (be w - ν))
    (sB := sin (al θ w - ν)) (by linarith) (by linarith)
    (by linarith : edgeMin K ν - ⟪z, v ν⟫ ≤ 0) (by linarith : 0 ≤ edgeMax K ν - ⟪z, v ν⟫)
    (by rcases not_mem_wedge hG hw hcM with h | h
        · right; rw [gM] at h; linarith
        · left; rw [gM] at h; linarith)
    (by rcases not_mem_wedge hG hw hcP with h | h
        · right; rw [gP] at h; linarith
        · left; rw [gP] at h; linarith)
  have eB : be w - ν = w - t := by rw [hν]; unfold be; ring
  rw [eB] at cases
  have eA : al θ w - ν = w - t - θ := by rw [hν]; unfold al be; ring
  rw [eA] at cases
  rcases cases with ⟨hsB, hsA, -, hAP⟩ | ⟨-, hsB, hAM, hBP⟩
  · -- the excluded case `t − u > π − θ`
    exfalso
    have hwt : w < t := by
      by_contra h; push_neg at h
      have : 0 ≤ sin (w - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [ht.1, hw.2, pi_pos])
      linarith
    have hwt' : π - θ ≤ t - w := by
      by_contra h; push_neg at h
      have : sin (w - t - θ) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2])
        (by linarith)
      linarith
    have := aval_le hK hg hπ hlen0 ht.1 ht.2.le hw.1 hwt' heP
    have h2 := gP (al θ w)
    rw [eA] at h2
    unfold Aval at *
    linarith
  · -- the separating case: `t < u`, `t < θ/2`
    have hwt : t < w := by
      by_contra h; push_neg at h
      have : sin (w - t) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [ht.1, hw.2, pi_pos])
      linarith
    have htθ : t < θ / 2 := by
      by_contra h; push_neg at h
      have := bval_nonneg hK hπ h hw.2 hwt hz
      unfold Bval at this; linarith
    refine sep_reflect_of hG.compact (by linarith [pi_pos]) hπ hw (ν := ν) (z := z) ?_ ?_ ?_ ?_ hcP hcM
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hν]; unfold be; linarith [ht.1]
    · rw [hν]; unfold be; linarith
    · rw [hν]; unfold al be; linarith [ht.1, hw.2]
    · rw [hν]; unfold be; linarith
    · rw [hG.supp ν hνJ]; exact heP.2
    · rw [hG.supp ν hνJ]; exact heM.2
    · rw [hG.supp ν hνJ]; exact hz.2
    · rw [hG.supp _ hβJ, gP, eB]; linarith
    · rw [hG.supp _ hαJ, gM, eA]; linarith
    · rw [hG.supp _ hαJ]; exact hzA
    · rw [hG.supp _ hβJ]; exact hzB

end L2066

open L2066 in
/-- **Lemma 20.6.6** (a face crossing the niche separates the generating set). -/
theorem lem2066 : Lem2066 := by
  intro θ h0 h1 K S hG hg hlen t ht w hw
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  exact ⟨fun ⟨z, hz, hzW⟩ => sep_al h0 hπ hG hg hlen ht hw hz hzW,
    fun ⟨z, hz, hzW⟩ => sep_be h0 hπ hG hg hlen ht hw hz hzW⟩

end AngledSofa.Obtuse.PatternI.C2076
