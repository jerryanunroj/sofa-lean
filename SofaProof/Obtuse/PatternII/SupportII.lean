import SofaProof.Obtuse.PatternII.Crossings
import SofaProof.Teardrop.AreaVolume
import SofaProof.Obtuse.PatternII.Concavity
import Sofa.TangentCap
import Sofa.CapHalf
import Sofa.DirDerivQ

/-!
# Pattern II: the right boundary in support data (Lemma 17.5.4)

For a cap `K` of full height and `π/2 < θ < π`, with data `a = dataA K θ`, `b = dataB K` on
`[0, γ]`, `γ = π − θ`, this file proves (`integral_xK`)

  `∫_{-1/2}^{1/2} x_K = ½ ∫_0^γ (a² − a'² + b² − b'²) + G_V(a(0), b(γ))`,

where `G_V` (`gapV`) is the contribution of the tip `V`, the intersection of the support lines
with normals `e₁(0)` and `e₂(γ)`. This is the case `b_* = γ` of **Lemma 17.5.4**, written with
the support values themselves (Lipschitz data, no density argument).

The proof follows the paper: truncate far to the left (`K_R = K ∩ {z₁ ≥ m}`), apply the support
area formula `|K_R| = ½ ∮ (h² − h'²)` (sofa-formal's
`Sofa.volumeReal_eq_integral_sq_sub_sq_of_convex`), and split the circle of normals into the two
arcs `e₂(t)`, `e₁(t)` and the three gaps. The tip `V` lies in `K` (`tip_mem`, from the two
contacts at the ends, as in the proof of Lemma 17.5.4 via the normal gaps), and on each gap the
support function is that of a single vertex (`V`, `(m, 1/2)`, `(m, −1/2)`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal Interval

namespace SupportII

variable {θ : ℝ}

/-- On a closed interval where `h_K(φ) = p cos φ + q sin φ` (a single vertex `(p, q)`),
`∫ (h_K² − (e⁺_K)²) = [−h h']`. -/
theorem integral_sq_sub_sq_of_eq_vertex {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty)
    {α β p q : ℝ} (hab : α ≤ β) (hP : ∀ t ∈ Icc α β, supportFn K t = p * cos t + q * sin t) :
    ∫ t in α..β, (supportFn K t ^ 2 - edgeMax K t ^ 2) =
      (p * cos α + q * sin α) * (-p * sin α + q * cos α) -
        (p * cos β + q * sin β) * (-p * sin β + q * cos β) := by
  have hae : ∀ᵐ t ∂volume, t ∈ Ι α β →
      supportFn K t ^ 2 - edgeMax K t ^ 2 =
        (p * cos t + q * sin t) ^ 2 - (-p * sin t + q * cos t) ^ 2 := by
    have hb : ∀ᵐ t ∂volume, t ∉ ({β} : Set ℝ) := (Set.countable_singleton β).ae_notMem volume
    filter_upwards [ae_deriv_supportFn hK hne, hb] with t hdt htb ht
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Ioo α β := ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using htb)⟩
    have hev : supportFn K =ᶠ[𝓝 t] fun s => p * cos s + q * sin s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht'.1 ht'.2)
        fun s hs => hP s (Ioo_subset_Icc_self hs)
    have hder : HasDerivAt (supportFn K) (-p * sin t + q * cos t) t :=
      ((((hasDerivAt_cos t).const_mul p).add ((hasDerivAt_sin t).const_mul q)).congr_of_eventuallyEq
        hev).congr_deriv (by ring)
    rw [← hdt, hder.deriv, hP t (Ioo_subset_Icc_self ht')]
  rw [intervalIntegral.integral_congr_ae hae]
  have hd : ∀ t ∈ uIcc α β, HasDerivAt
      (fun t => -((p * cos t + q * sin t) * (-p * sin t + q * cos t)))
      ((p * cos t + q * sin t) ^ 2 - (-p * sin t + q * cos t) ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_cos t).const_mul p).add ((hasDerivAt_sin t).const_mul q)
    have h2 := ((hasDerivAt_sin t).const_mul (-p)).add ((hasDerivAt_cos t).const_mul q)
    exact (h1.mul h2).neg.congr_deriv (by simp only [Pi.add_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The contribution of the tip gap: with `V` the intersection of the support lines
`e₁(0) · z = a₀`, `e₂(γ) · z = b_γ`, `½ ∫_{π/2−θ}^{θ−π/2} (h² − h'²)`. -/
def gapV (θ a₀ bγ : ℝ) : ℝ :=
  -(cos θ * (a₀ + bγ) ^ 2) / (4 * sin θ) + sin θ * (a₀ - bγ) ^ 2 / (4 * cos θ)

/-- The tip `V = ((a(0) + b(γ))/(2s), (b(γ) − a(0))/(2c))` (Section 17.5). -/
def tip (K : Set ℝ²) (θ : ℝ) : ℝ² :=
  !₂[(dataA K θ 0 + dataB K (π - θ)) / (2 * sin θ),
    (dataB K (π - θ) - dataA K θ 0) / (2 * cos θ)]

theorem cos_neg' (h0 : π / 2 < θ) (h1 : θ < π) : cos θ < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])

section Main

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
include h0 h1 hK hFH

/-- The tip lies in `K` (the gap from `e₂(γ)` to `e₁(0)` has the common vertex `V`). -/
theorem tip_mem : tip K θ ∈ K := by
  have hs := Crossings.sinθ_pos h0 h1
  have hc := cos_neg' h0 h1
  have hc' := hc.ne
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  obtain ⟨xt, hxt⟩ := Crossings.exists_trunc hK hθ hFH
  have hγ : 0 ≤ π - θ := by linarith
  have i0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ⟩
  have iγ : π - θ ∈ Icc 0 (π - θ) := ⟨hγ, le_rfl⟩
  obtain ⟨A, hA, -, hAe⟩ := Crossings.exists_contactA h0 h1 hK hFH xt hxt i0
  obtain ⟨C, hC, -, hCe⟩ := Crossings.exists_contactC h0 h1 hK hFH xt hxt iγ
  have hA2 := le_dataB (hK.bdd iγ).2 hA
  have hC1 := le_dataA (hK.bdd i0).1 hC
  set a₀ := dataA K θ 0
  set bγ := dataB K (π - θ)
  rw [inner_eq] at hAe hA2 hC1 hCe
  simp only [e1_zero, e1_one, e2_zero, e2_one, add_zero, sin_pi_sub, cos_pi_sub] at hAe hA2 hC1 hCe
  have hAH := hK.subset hA
  have hCH := hK.subset hC
  simp only [Hc, mem_ofPred_eq] at hAH hCH
  set V := tip K θ with hV
  have V0 : V 0 = (a₀ + bγ) / (2 * sin θ) := by simp [hV, tip, a₀, bγ]
  have V1 : V 1 = (bγ - a₀) / (2 * cos θ) := by simp [hV, tip, a₀, bγ]
  have eA : sin θ * V 0 - cos θ * V 1 = a₀ := by
    rw [V0, V1]; field_simp; ring
  have eB : sin θ * V 0 + cos θ * V 1 = bγ := by
    rw [V0, V1]; field_simp; ring
  -- `V₂` lies between the heights of the two contacts
  have hVA : V 1 ≤ A 1 := by
    have : 2 * cos θ * A 1 ≤ 2 * cos θ * V 1 := by nlinarith
    nlinarith
  have hVC : C 1 ≤ V 1 := by
    have : 2 * cos θ * V 1 ≤ 2 * cos θ * C 1 := by nlinarith
    nlinarith
  rw [hK.eq_capII]
  refine ⟨⟨by linarith [hCH.1], by linarith [hAH.2]⟩, mem_iInter₂.2 fun t ht => ⟨?_, ?_⟩⟩
  · have hle := le_dataA (hK.bdd ht).1 hA
    rw [inner_eq] at hle ⊢
    simp only [e1_zero, e1_one] at hle ⊢
    have hst := Crossings.sins_nonneg h0 h1 ht
    have key : ∀ z : ℝ², sin θ * (z 0 * sin (θ + t) + z 1 * -cos (θ + t)) =
        sin (θ + t) * (sin θ * z 0 - cos θ * z 1) + z 1 * sin t := fun z => by
      rw [sin_add, cos_add]; ring_nf; rw [sin_sq]; ring
    have k1 := key V
    have k2 := key A
    rw [eA] at k1
    have hA0 : sin θ * A 0 - cos θ * A 1 = a₀ := by linarith
    rw [hA0] at k2
    have : sin θ * (V 0 * sin (θ + t) + V 1 * -cos (θ + t)) ≤
        sin θ * dataA K θ t := by nlinarith [mul_le_mul_of_nonneg_left hVA hst]
    exact le_of_mul_le_mul_left this hs
  · have hle := le_dataB (hK.bdd ht).2 hC
    rw [inner_eq] at hle ⊢
    simp only [e2_zero, e2_one] at hle ⊢
    have hst := Crossings.sinS_nonneg h0 h1 ht
    have key : ∀ z : ℝ², sin θ * (z 0 * sin t + z 1 * -cos t) =
        sin t * (sin θ * z 0 + cos θ * z 1) - z 1 * sin (θ + t) := fun z => by
      rw [sin_add]; ring
    have k1 := key V
    have k2 := key C
    rw [eB] at k1
    have hC0 : sin θ * C 0 + cos θ * C 1 = bγ := by linarith
    rw [hC0] at k2
    have : sin θ * (V 0 * sin t + V 1 * -cos t) ≤ sin θ * dataB K t := by
      nlinarith [mul_le_mul_of_nonneg_left hVC hst]
    exact le_of_mul_le_mul_left this hs

end Main

/-- The truncation `K_R = K ∩ {z₁ ≥ m}` (proof of Lemma 17.5.4). -/
def trunc (K : Set ℝ²) (m : ℝ) : Set ℝ² := K ∩ {z | m ≤ z 0}

section Trunc

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
  {m xt : ℝ} (hxt : ∀ z ∈ K, !₂[max (z 0) xt, z 1] ∈ K) (hmt : m ≤ xt)
  (hml : ∀ h ∈ Icc (-(1 / 2) : ℝ) (1 / 2), !₂[m, h] ∈ K) (hmV : m ≤ tip K θ 0)

include hK in
theorem isCompact_trunc : IsCompact (trunc K m) := by
  obtain ⟨M, hM⟩ := Crossings.bddAbove_x hK
  have hc0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  refine IsCompact.of_isClosed_subset (((isCompact_Icc (a := m) (b := M)).prod
    (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).image
    (f := fun p : ℝ × ℝ => !₂[p.1, p.2]) (by fun_prop))
    (hK.isClosed.inter (isClosed_le continuous_const hc0)) ?_
  rintro z ⟨hz, hz0⟩
  exact ⟨(z 0, z 1), ⟨⟨hz0, hM z hz⟩, (hK.subset hz).1, (hK.subset hz).2⟩, Crossings.mk_eq z⟩

include hK in
theorem convex_trunc : Convex ℝ (trunc K m) := by
  refine hK.convex.inter ?_
  have : {z : ℝ² | m ≤ z 0} = (fun z : ℝ² => z 0) ⁻¹' Ici m := rfl
  rw [this]
  exact (convex_Ici m).affine_preimage
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap).toLinearMap.toAffineMap

include h0 h1 hK hFH hmV in
theorem tip_mem_trunc : tip K θ ∈ trunc K m := ⟨tip_mem h0 h1 hK hFH, hmV⟩

include h0 h1 hK hFH hmV in
theorem nonempty_trunc : (trunc K m).Nonempty := ⟨_, tip_mem_trunc h0 h1 hK hFH hmV⟩

include h0 h1 hK hFH hxt hmt hmV in
/-- On the arc `e₂(t)`, `h_{K_R} = b`. -/
theorem supportFn_arcB {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    supportFn (trunc K m) (t - π / 2) = dataB K t := by
  have hc := isCompact_trunc hK (m := m)
  have hne := nonempty_trunc h0 h1 hK hFH hmV
  refine le_antisymm ((supportFn_le_iff hc hne _ _).2 fun p hp => ?_) ?_
  · exact le_dataB (hK.bdd ht).2 hp.1
  · obtain ⟨C, hC, hC0, hCe⟩ := Crossings.exists_contactC h0 h1 hK hFH xt hxt ht
    have := le_supportFn hc (⟨hC, hmt.trans hC0⟩ : C ∈ trunc K m) (t - π / 2)
    exact hCe ▸ this

include h0 h1 hK hFH hxt hmt hmV in
/-- On the arc `e₁(t)`, `h_{K_R} = a`. -/
theorem supportFn_arcA {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    supportFn (trunc K m) (π / 2 - (π - θ) + t) = dataA K θ t := by
  have hc := isCompact_trunc hK (m := m)
  have hne := nonempty_trunc h0 h1 hK hFH hmV
  refine le_antisymm ((supportFn_le_iff hc hne _ _).2 fun p hp => ?_) ?_
  · exact le_dataA (hK.bdd ht).1 hp.1
  · obtain ⟨A, hA, hA0, hAe⟩ := Crossings.exists_contactA h0 h1 hK hFH xt hxt ht
    have := le_supportFn hc (⟨hA, hmt.trans hA0⟩ : A ∈ trunc K m) (π / 2 - (π - θ) + t)
    exact hAe ▸ this

include h0 h1 hK hFH hmV in
/-- On the tip gap, `h_{K_R}` is the support function of the vertex `V`. -/
theorem supportFn_gapV {φ : ℝ} (hφ : φ ∈ Icc (π / 2 - θ) (θ - π / 2)) :
    supportFn (trunc K m) φ = tip K θ 0 * cos φ + tip K θ 1 * sin φ := by
  have hc := isCompact_trunc hK (m := m)
  have hne := nonempty_trunc h0 h1 hK hFH hmV
  have hs := Crossings.sinθ_pos h0 h1
  have hcθ := cos_neg' h0 h1
  have hc' := hcθ.ne
  set V := tip K θ with hV
  have V0 : V 0 = (dataA K θ 0 + dataB K (π - θ)) / (2 * sin θ) := by simp [hV, tip]
  have V1 : V 1 = (dataB K (π - θ) - dataA K θ 0) / (2 * cos θ) := by simp [hV, tip]
  have eA : sin θ * V 0 - cos θ * V 1 = dataA K θ 0 := by
    rw [V0, V1]; field_simp; ring
  have eB : sin θ * V 0 + cos θ * V 1 = dataB K (π - θ) := by
    rw [V0, V1]; field_simp; ring
  have hγ : 0 ≤ π - θ := by linarith
  have i0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ⟩
  have iγ : π - θ ∈ Icc 0 (π - θ) := ⟨hγ, le_rfl⟩
  refine le_antisymm ((supportFn_le_iff hc hne _ _).2 fun p hp => ?_) ?_
  · have hpA := le_dataA (hK.bdd i0).1 hp.1
    have hpB := le_dataB (hK.bdd iγ).2 hp.1
    rw [inner_eq] at hpA hpB ⊢
    simp only [e1_zero, e1_one, e2_zero, e2_one, add_zero, sin_pi_sub, cos_pi_sub,
      u_coord_zero, u_coord_one] at hpA hpB ⊢
    have k1 : cos θ * cos φ - sin θ * sin φ ≤ 0 := by
      rw [← cos_add]
      exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hφ.1]) (by linarith [hφ.2])
    have k2 : cos θ * cos φ + sin θ * sin φ ≤ 0 := by
      rw [← cos_sub]
      exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hφ.2]) (by linarith [hφ.1])
    have d1 : 0 ≤ sin θ * (V 0 - p 0) - cos θ * (V 1 - p 1) := by linarith
    have d2 : 0 ≤ sin θ * (V 0 - p 0) + cos θ * (V 1 - p 1) := by linarith
    have key : 2 * sin θ * cos θ * ((V 0 - p 0) * cos φ + (V 1 - p 1) * sin φ) =
        (cos θ * cos φ - sin θ * sin φ) * (sin θ * (V 0 - p 0) - cos θ * (V 1 - p 1)) +
        (cos θ * cos φ + sin θ * sin φ) * (sin θ * (V 0 - p 0) + cos θ * (V 1 - p 1)) := by ring
    have hneg : 2 * sin θ * cos θ * ((V 0 - p 0) * cos φ + (V 1 - p 1) * sin φ) ≤ 0 := by
      rw [key]; nlinarith [mul_nonpos_of_nonpos_of_nonneg k1 d1, mul_nonpos_of_nonpos_of_nonneg k2 d2]
    have hsc : 2 * sin θ * cos θ < 0 := by nlinarith
    have : 0 ≤ (V 0 - p 0) * cos φ + (V 1 - p 1) * sin φ := by
      by_contra hn
      rw [not_le] at hn
      nlinarith [mul_pos_of_neg_of_neg hsc hn]
    linarith
  · have := le_supportFn hc (tip_mem_trunc h0 h1 hK hFH hmV) φ
    rw [inner_eq] at this
    simpa using this

include hml in
/-- On the upper left gap, `h_{K_R}` is the support function of `(m, 1/2)`. -/
theorem supportFn_gapTop (hc : IsCompact (trunc K m)) (hne : (trunc K m).Nonempty)
    (hK : IsCapII θ K) {φ : ℝ} (hφ : φ ∈ Icc (π / 2) π) :
    supportFn (trunc K m) φ = m * cos φ + 1 / 2 * sin φ := by
  have hcs : cos φ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2, pi_pos])
  have hsn : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1, pi_pos]) hφ.2
  refine le_antisymm ((supportFn_le_iff hc hne _ _).2 fun p hp => ?_) ?_
  · rw [inner_eq]
    simp only [u_coord_zero, u_coord_one]
    have h2 := (hK.subset hp.1).2
    nlinarith [mul_le_mul_of_nonpos_right hp.2 hcs, mul_le_mul_of_nonneg_right h2 hsn]
  · have := le_supportFn hc (⟨hml _ ⟨by norm_num, le_rfl⟩, by simp⟩ : !₂[m, 1 / 2] ∈ trunc K m) φ
    rw [inner_eq] at this
    simpa using this

include hml in
/-- On the lower left gap, `h_{K_R}` is the support function of `(m, −1/2)`. -/
theorem supportFn_gapBot (hc : IsCompact (trunc K m)) (hne : (trunc K m).Nonempty)
    (hK : IsCapII θ K) {φ : ℝ} (hφ : φ ∈ Icc π (3 * π / 2)) :
    supportFn (trunc K m) φ = m * cos φ + -(1 / 2) * sin φ := by
  have hcs : cos φ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [hφ.1, pi_pos])
    (by linarith [hφ.2])
  have hsn : sin φ ≤ 0 := by
    have := sin_nonpos_of_nonpos_of_neg_pi_le (x := φ - 2 * π) (by linarith [hφ.2, pi_pos])
      (by linarith [hφ.1])
    rwa [sin_sub_two_pi] at this
  refine le_antisymm ((supportFn_le_iff hc hne _ _).2 fun p hp => ?_) ?_
  · rw [inner_eq]
    simp only [u_coord_zero, u_coord_one]
    have h2 := (hK.subset hp.1).1
    nlinarith [mul_le_mul_of_nonpos_right hp.2 hcs, mul_le_mul_of_nonpos_right h2 hsn]
  · have := le_supportFn hc (⟨hml _ ⟨le_rfl, by norm_num⟩, by simp⟩ :
      !₂[m, -(1 / 2)] ∈ trunc K m) φ
    rw [inner_eq] at this
    simpa using this

include hml in
/-- `|K_R| = ∫ x_K − m`: the sections of `K_R` are `[m, x_K(h)]`. -/
theorem volumeReal_trunc (hK : IsCapII θ K) (hθ : 0 ≤ θ) (hFH : IsFullHeight K) :
    volume.real (trunc K m) = (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) - m := by
  have hmeas : MeasurableSet (trunc K m) := (isCompact_trunc hK).isClosed.measurableSet
  have hge : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), m ≤ xK K y := fun y hy => by
    simpa using Crossings.le_xK hK (hml y hy)
  have hsl : ∀ y, volume {x : ℝ | !₂[x, y] ∈ trunc K m} =
      (Icc (-(1 / 2) : ℝ) (1 / 2)).indicator (fun y => ENNReal.ofReal (xK K y - m)) y := by
    intro y
    by_cases hy : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
    · rw [indicator_of_mem hy]
      have : {x : ℝ | !₂[x, y] ∈ trunc K m} = Icc m (xK K y) := by
        ext x
        constructor
        · rintro ⟨hx, hx0⟩
          exact ⟨by simpa using hx0, by simpa using Crossings.le_xK hK hx⟩
        · rintro ⟨hx0, hx1⟩
          refine ⟨?_, by simpa using hx0⟩
          have := hK.sub_mem hθ (Crossings.xK_mem hK hθ hFH hy) (sub_nonneg.2 hx1)
          convert this using 1
          ext i; fin_cases i <;> simp
      rw [this, Real.volume_Icc]
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ trunc K m} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx, -⟩
        have := hK.subset hx
        exact hy (by simpa [Hc] using this)
      rw [this, measure_empty]
  have hint : IntegrableOn (fun y => xK K y - m) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have := Crossings.integrableOn_xK hK hθ hFH
    rw [← integrableOn_Icc_iff_integrableOn_Ioo] at this
    exact this.sub (integrableOn_const (by simp))
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-(1 / 2) : ℝ) (1 / 2))] fun y => xK K y - m :=
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy =>
      sub_nonneg.2 (hge y hy))
  rw [Measure.real, Teardrop.volume_eq_lintegral_slices hmeas, funext hsl,
    lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), Teardrop.setIntegral_Icc_eq (by norm_num),
    intervalIntegral.integral_sub (by
      have := Crossings.integrableOn_xK hK hθ hFH
      rw [← integrableOn_Icc_iff_integrableOn_Ioo] at this
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 this)
      intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

end Trunc

/-- **Lemma 17.5.4** (`b_* = γ`, Lipschitz support data): for a cap of full height,
`∫ x_K = ½ ∫_0^γ (a² − a'²) + ½ ∫_0^γ (b² − b'²) + G_V(a(0), b(γ))`. -/
theorem integral_xK {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K)
    (hFH : IsFullHeight K) :
    ∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h =
      (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), (dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2)) +
      (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), (dataB K t ^ 2 - deriv (dataB K) t ^ 2)) +
      gapV θ (dataA K θ 0) (dataB K (π - θ)) := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hpi := pi_pos
  have hs := Crossings.sinθ_pos h0 h1
  have hcθ := cos_neg' h0 h1
  have hs' := hs.ne'
  have hc' := hcθ.ne
  obtain ⟨xt, hxt⟩ := Crossings.exists_trunc hK hθ hFH
  obtain ⟨xl, hxl⟩ := Crossings.exists_left hK hθ hFH
  set m := min (min xt xl) (tip K θ 0) with hm
  have hmt : m ≤ xt := (min_le_left _ _).trans (min_le_left _ _)
  have hmV : m ≤ tip K θ 0 := min_le_right _ _
  have hml : ∀ h ∈ Icc (-(1 / 2) : ℝ) (1 / 2), !₂[m, h] ∈ K := fun h hh => by
    have := hK.sub_mem hθ (hxl h hh) (r := xl - m)
      (sub_nonneg.2 ((min_le_left _ _).trans (min_le_right _ _)))
    convert this using 1
    ext i; fin_cases i <;> simp
  have hc := isCompact_trunc hK (m := m)
  have hne := nonempty_trunc h0 h1 hK hFH hmV
  have hconv := convex_trunc hK (m := m)
  have hV := volumeReal_eq_integral_sq_sub_sq_of_convex hc hconv hne (-(π / 2))
  rw [volumeReal_trunc hml hK hθ hFH, show -(π / 2) + 2 * π = 3 * π / 2 by ring] at hV
  set F : ℝ → ℝ := fun t => supportFn (trunc K m) t ^ 2 - edgeMax (trunc K m) t ^ 2 with hF
  have hi : ∀ x y : ℝ, IntervalIntegrable F volume x y :=
    fun x y => (((continuous_supportFn hc hne).pow 2).intervalIntegrable x y).sub
      (intervalIntegrable_edgeMax_sq hc hne x y)
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hi (-(π / 2)) (π / 2 - θ))
    (hi (π / 2 - θ) (θ - π / 2))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi (-(π / 2)) (θ - π / 2))
    (hi (θ - π / 2) (π / 2))
  have s3 := intervalIntegral.integral_add_adjacent_intervals (hi (-(π / 2)) (π / 2))
    (hi (π / 2) π)
  have s4 := intervalIntegral.integral_add_adjacent_intervals (hi (-(π / 2)) π)
    (hi π (3 * π / 2))
  -- the gaps
  have gV := integral_sq_sub_sq_of_eq_vertex hc hne (α := π / 2 - θ) (β := θ - π / 2)
    (by linarith) fun φ hφ => supportFn_gapV h0 h1 hK hFH hmV hφ
  have gT := integral_sq_sub_sq_of_eq_vertex hc hne (α := π / 2) (β := π)
    (by linarith) fun φ hφ => supportFn_gapTop hml hc hne hK hφ
  have gB := integral_sq_sub_sq_of_eq_vertex hc hne (α := π) (β := 3 * π / 2)
    (by linarith) fun φ hφ => supportFn_gapBot hml hc hne hK hφ
  have e32c : cos (3 * π / 2) = 0 := by
    rw [show (3 : ℝ) * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have e32s : sin (3 * π / 2) = -1 := by
    rw [show (3 : ℝ) * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  rw [cos_pi_div_two_sub, sin_pi_div_two_sub, cos_sub_pi_div_two, sin_sub_pi_div_two] at gV
  rw [cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi] at gT
  rw [cos_pi, sin_pi, e32c, e32s] at gB
  -- the two arcs
  have hγ : 0 ≤ π - θ := by linarith
  have hB : ∫ t in (-(π / 2))..(π / 2 - θ), F t =
      ∫ t in (0 : ℝ)..(π - θ), (dataB K t ^ 2 - deriv (dataB K) t ^ 2) := by
    have := intervalIntegral.integral_comp_add_right F (-(π / 2)) (a := 0) (b := π - θ)
    rw [zero_add, show π - θ + -(π / 2) = π / 2 - θ by ring] at this
    rw [← this]
    refine Concavity.integral_congr_ioo hγ ?_
    filter_upwards [ae_deriv_supportFn_add hc hne (-(π / 2))] with t hdt ht
    have hev : (fun s => supportFn (trunc K m) (s + -(π / 2))) =ᶠ[𝓝 t] dataB K :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => by
        rw [← sub_eq_add_neg]
        exact supportFn_arcB h0 h1 hK hFH hxt hmt hmV (Ioo_subset_Icc_self hs)
    simp only [hF]
    rw [← hdt, hev.deriv_eq, ← sub_eq_add_neg,
      supportFn_arcB h0 h1 hK hFH hxt hmt hmV (Ioo_subset_Icc_self ht)]
  have hA : ∫ t in (θ - π / 2)..(π / 2), F t =
      ∫ t in (0 : ℝ)..(π - θ), (dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2) := by
    have := intervalIntegral.integral_comp_add_right F (θ - π / 2) (a := 0) (b := π - θ)
    rw [zero_add, show π - θ + (θ - π / 2) = π / 2 by ring] at this
    rw [← this]
    refine Concavity.integral_congr_ioo hγ ?_
    filter_upwards [ae_deriv_supportFn_add hc hne (θ - π / 2)] with t hdt ht
    have e : ∀ s : ℝ, s + (θ - π / 2) = π / 2 - (π - θ) + s := fun s => by ring
    have hev : (fun s => supportFn (trunc K m) (s + (θ - π / 2))) =ᶠ[𝓝 t] dataA K θ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => by
        rw [e]
        exact supportFn_arcA h0 h1 hK hFH hxt hmt hmV (Ioo_subset_Icc_self hs)
    simp only [hF]
    rw [← hdt, hev.deriv_eq, e,
      supportFn_arcA h0 h1 hK hFH hxt hmt hmV (Ioo_subset_Icc_self ht)]
  rw [← s4, ← s3, ← s2, ← s1, hA, hB, gV, gT, gB] at hV
  have V0 : tip K θ 0 = (dataA K θ 0 + dataB K (π - θ)) / (2 * sin θ) := by simp [tip]
  have V1 : tip K θ 1 = (dataB K (π - θ) - dataA K θ 0) / (2 * cos θ) := by simp [tip]
  rw [V0, V1] at hV
  rw [gapV]
  generalize (∫ t in (0 : ℝ)..(π - θ), (dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2)) = I1 at hV ⊢
  generalize (∫ t in (0 : ℝ)..(π - θ), (dataB K t ^ 2 - deriv (dataB K) t ^ 2)) = I2 at hV ⊢
  generalize (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) = X at hV ⊢
  field_simp at hV ⊢
  linear_combination hV

end SupportII

end AngledSofa.Obtuse
