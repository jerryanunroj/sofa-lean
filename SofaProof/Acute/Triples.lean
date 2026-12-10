import SofaProof.Acute.Interfaces2
import SofaProof.Acute.DensityConsequences

/-!
# Theorem 9.4.7: the triple `(K, B_K, D_K)` lies in `L_θ`

For a θ-cap `K ∈ K^i_θ` (Definition 9.4.1) that contains its niche, the two tail bodies
`B_K = K ∩ ⋂_{t ∈ [φ, θ]} H^b_K(t)` and `D_K = K ∩ ⋂_{t ∈ [0, θ − φ]} H^d_K(t)` satisfy the
wall inequalities of Definition 9.4.6 with equality at both ends (`thm947 : Thm947`).

* `InjCond.hasDerivWithinAt_innerC`: under (I1), the inner corner `q_K` has derivative
  `(g v_α + f v_β)/s − (v_α + v_β)/(1 + c)` on `[0, θ]` (Lemma 7.1.1 and Equation (9.1)).
* `InjCond.strictAntiOn_innerC_al`, `InjCond.strictMonoOn_innerC_be`: the monotonicity claims
  of **Lemma 9.4.5** (1) and (2), from (I2).
* `inner_le_of_cone_al`, `inner_le_of_cone_be`: the cone claims of Lemma 9.4.5.
* `exists_mem_line_pos`: a line that meets the floor strictly between `V_L` and `V_R` contains a
  point of `K` of positive height (the cap has interior; proof of Theorem 9.4.7, with
  **Lemma 9.4.4**).
* `exists_cut_contact_B`, `exists_cut_contact_D`: the surviving cut contacts.
* `thm947 : Thm947`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {K : Set ℝ²}

theorem hasDerivAt_wθ_aux (θ t : ℝ) :
    HasDerivAt (wθ θ) ((1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) t := by
  have h1 : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
    (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)
  have h2 : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
    (hasDerivAt_u (be t)).comp_add_const t (π / 2)
  exact (h1.add h2).const_smul (1 + cos θ)⁻¹

/-- `sin (b − a) u_c = sin (b − c) u_a + sin (c − a) u_b`. -/
theorem sin_smul_u (a b c : ℝ) :
    sin (b - a) • u c = sin (b - c) • u a + sin (c - a) • u b := by
  refine ext_two ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_zero, u_coord_one,
      sin_sub] <;> ring

theorem Setup.self (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩

namespace InjCond

variable (hK : IsCapθ θ θ K) (hI : InjCond θ K)
include hK hI

/-- (I1): no atoms at `α(t)`, `t ∈ [0, θ)`. -/
theorem edgeLength_al {t : ℝ} (ht : t ∈ Ico 0 θ) : edgeLength K (al θ t) = 0 := by
  have h0 := hI.noAtoms (al θ t)
    (Or.inl ⟨by simp only [al]; linarith [ht.1], by simp only [al]; linarith [ht.2]⟩)
  rw [sigmaK_singleton hK.isCompact hK.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0) (edgeLength_nonneg hK.isCompact hK.nonempty _)

/-- (I1): no atoms at `β(t)`, `t ∈ (0, θ]`. -/
theorem edgeLength_be {t : ℝ} (ht : t ∈ Ioc 0 θ) : edgeLength K (be t) = 0 := by
  have h0 := hI.noAtoms (be t)
    (Or.inr ⟨by simp only [be]; linarith [ht.1], by simp only [be]; linarith [ht.2]⟩)
  rw [sigmaK_singleton hK.isCompact hK.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0) (edgeLength_nonneg hK.isCompact hK.nonempty _)

theorem armFp_eq {t : ℝ} (ht : t ∈ Ico 0 θ) : armFp θ K t = armFm θ K t := by
  have := vtxP_sub_vtxM K (al θ t)
  rw [hI.edgeLength_al hK ht, zero_smul, sub_eq_zero] at this
  simp only [armFp, armFm, this]

/-- Under (I1) the inner corner `q_K = y_K − w` has derivative
`(g v_α + f v_β)/s − (v_α + v_β)/(1 + c)` on `[0, θ]` (Lemma 7.1.1, Equation (9.1)). -/
theorem hasDerivWithinAt_innerC (hS : Setup θ θ) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    HasDerivWithinAt (innerC θ K)
      ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t)) -
        (1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) (Icc 0 θ) t :=
  (hasDerivWithinAt_outerC_of hK.isCompact hK.nonempty (fun _ h => hI.edgeLength_al hK h)
    (fun _ h => hI.edgeLength_be hK h) hS ht).sub (hasDerivAt_wθ_aux θ t).hasDerivWithinAt

theorem continuousOn_innerC (hS : Setup θ θ) : ContinuousOn (innerC θ K) (Icc 0 θ) :=
  fun _ ht => (hI.hasDerivWithinAt_innerC hK hS ht).continuousWithinAt

theorem hasDerivAt_inner_innerC (hS : Setup θ θ) {x : ℝ} (hx : x ∈ Ioo 0 θ) (c : ℝ²) :
    HasDerivAt (fun t => ⟪innerC θ K t, c⟫)
      ((sin θ)⁻¹ * (armGp θ K x * ⟪v (al θ x), c⟫ + armFm θ K x * ⟪v (be x), c⟫) -
        (1 + cos θ)⁻¹ * (⟪v (al θ x), c⟫ + ⟪v (be x), c⟫)) x := by
  have hd := ((hI.hasDerivWithinAt_innerC hK hS (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).inner ℝ (hasDerivAt_const x c)
  refine hd.congr_deriv ?_
  simp only [inner_zero_right, zero_add, inner_sub_left, inner_smul_left, inner_add_left,
    RCLike.conj_to_real]

/-- **Lemma 9.4.5(1)** (monotonicity): `t ↦ q_K(t) · u_{α(φ)}` is strictly decreasing on
`[φ, θ]`. -/
theorem strictAntiOn_innerC_al (hS : Setup θ θ) (hφ0 : 0 < φ) (hφθ : φ < θ) :
    StrictAntiOn (fun t => ⟪innerC θ K t, u (al θ φ)⟫) (Icc φ θ) := by
  have hsn := hS.sin_pos
  have hτ := tan_half_mul_one_add_cos hsn.ne'
  have hc1 : 0 < 1 + cos θ :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  have hinv : (1 + cos θ)⁻¹ = tan (θ / 2) / sin θ := by
    rw [eq_div_iff hsn.ne', ← hτ]; field_simp
  refine strictAntiOn_of_deriv_neg (convex_Icc φ θ) ?_ ?_
  · exact ((hI.continuousOn_innerC hK hS).mono (Icc_subset_Icc hφ0.le le_rfl)).inner
      continuousOn_const
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ∈ Ioo 0 θ := ⟨hφ0.trans hx.1, hx.2⟩
    rw [(hI.hasDerivAt_inner_innerC hK hS hx0 _).deriv]
    have e1 : ⟪v (al θ x), u (al θ φ)⟫ = -sin (x - φ) := by
      rw [inner_v_u_eq_sin, show al θ φ - al θ x = -(x - φ) by simp only [al]; ring, sin_neg]
    have e2 : ⟪v (be x), u (al θ φ)⟫ = -sin (θ + x - φ) := by
      rw [inner_v_u_eq_sin, show al θ φ - be x = -(θ + x - φ) by simp only [al, be]; ring,
        sin_neg]
    have hA : 0 < sin (x - φ) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, hS.θ_le, pi_pos])
    have hB : 0 < sin (θ + x - φ) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hS.θ_pos]) (by linarith [hx.2, hS.θ_le])
    have hf := hI.f_gt x hx0
    rw [hI.armFp_eq hK (Ioo_subset_Ico_self hx0)] at hf
    have hg := hI.g_gt x hx0
    rw [e1, e2, hinv]
    have key : (sin θ)⁻¹ * (armGp θ K x * -sin (x - φ) + armFm θ K x * -sin (θ + x - φ)) -
        tan (θ / 2) / sin θ * (-sin (x - φ) + -sin (θ + x - φ)) =
        -((armGp θ K x - tan (θ / 2)) * sin (x - φ) +
          (armFm θ K x - tan (θ / 2)) * sin (θ + x - φ)) / sin θ := by ring
    rw [key]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos (sub_pos.2 hg) hA)
      (mul_pos (sub_pos.2 hf) hB))) hsn

/-- **Lemma 9.4.5(2)** (monotonicity): `t ↦ q_K(t) · u_{β(θ − φ)}` is strictly increasing on
`[0, θ − φ]`. -/
theorem strictMonoOn_innerC_be (hS : Setup θ θ) (hφ0 : 0 < φ) (hφθ : φ < θ) :
    StrictMonoOn (fun t => ⟪innerC θ K t, u (be (θ - φ))⟫) (Icc 0 (θ - φ)) := by
  have hsn := hS.sin_pos
  have hτ := tan_half_mul_one_add_cos hsn.ne'
  have hinv : (1 + cos θ)⁻¹ = tan (θ / 2) / sin θ := by
    rw [eq_div_iff hsn.ne', ← hτ]
    have : 0 < 1 + cos θ :=
      by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
    field_simp
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (θ - φ)) ?_ ?_
  · exact ((hI.continuousOn_innerC hK hS).mono (Icc_subset_Icc le_rfl (by linarith))).inner
      continuousOn_const
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ∈ Ioo 0 θ := ⟨hx.1, by linarith [hx.2]⟩
    rw [(hI.hasDerivAt_inner_innerC hK hS hx0 _).deriv]
    have e1 : ⟪v (al θ x), u (be (θ - φ))⟫ = sin (2 * θ - φ - x) := by
      rw [inner_v_u_eq_sin, show be (θ - φ) - al θ x = 2 * θ - φ - x by simp only [al, be]; ring]
    have e2 : ⟪v (be x), u (be (θ - φ))⟫ = sin (θ - φ - x) := by
      rw [inner_v_u_eq_sin, show be (θ - φ) - be x = θ - φ - x by simp only [be]; ring]
    have hA : 0 < sin (2 * θ - φ - x) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, hS.θ_le])
    have hB : 0 < sin (θ - φ - x) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, hS.θ_le, pi_pos])
    have hf := hI.f_gt x hx0
    rw [hI.armFp_eq hK (Ioo_subset_Ico_self hx0)] at hf
    have hg := hI.g_gt x hx0
    rw [e1, e2, hinv]
    have key : (sin θ)⁻¹ * (armGp θ K x * sin (2 * θ - φ - x) + armFm θ K x * sin (θ - φ - x)) -
        tan (θ / 2) / sin θ * (sin (2 * θ - φ - x) + sin (θ - φ - x)) =
        ((armGp θ K x - tan (θ / 2)) * sin (2 * θ - φ - x) +
          (armFm θ K x - tan (θ / 2)) * sin (θ - φ - x)) / sin θ := by ring
    rw [key]
    exact div_pos (add_pos (mul_pos (sub_pos.2 hg) hA) (mul_pos (sub_pos.2 hf) hB)) hsn

end InjCond

/-- **Lemma 9.4.5(1)** (the cone): a point of `H^d_K(t) ∖ H^b_K(t)` with `φ ≤ t ≤ θ` lies weakly
below `q_K(t)` in the direction `u_{α(φ)}`. -/
theorem inner_le_of_cone_al (hS : Setup θ θ) (hφ0 : 0 ≤ φ) {t : ℝ} (hφt : φ ≤ t)
    (htθ : t ≤ θ) {p : ℝ²} (hb : supportFn K (be t) - 1 ≤ ⟪p, u (be t)⟫)
    (ha : ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1) :
    ⟪p, u (al θ φ)⟫ ≤ ⟪innerC θ K t, u (al θ φ)⟫ := by
  have hsn := hS.sin_pos
  have hc1 : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  have hid := congrArg (fun w => ⟪p - innerC θ K t, w⟫) (sin_smul_u (al θ t) (be t) (al θ φ))
  simp only [inner_add_right, inner_smul_right, inner_sub_left,
    inner_innerC_u_al hsn.ne' hc1, inner_innerC_u_be hsn.ne' hc1] at hid
  rw [show be t - al θ t = θ by simp only [al, be]; ring,
    show be t - al θ φ = θ + t - φ by simp only [al, be]; ring,
    show al θ φ - al θ t = φ - t by simp only [al]; ring] at hid
  have h1 : 0 ≤ sin (θ + t - φ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hS.θ_pos]) (by linarith [hS.θ_le])
  have h2 : sin (φ - t) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hS.θ_le, pi_pos])
  nlinarith [mul_nonneg h1 (by linarith : 0 ≤ supportFn K (al θ t) - 1 - ⟪p, u (al θ t)⟫),
    mul_nonneg (neg_nonneg.2 h2) (by linarith : 0 ≤ ⟪p, u (be t)⟫ - (supportFn K (be t) - 1))]

/-- **Lemma 9.4.5(2)** (the cone): a point of `H^b_K(t) ∖ H^d_K(t)` with `0 ≤ t ≤ χ ≤ θ` lies
weakly below `q_K(t)` in the direction `u_{β(χ)}`. -/
theorem inner_le_of_cone_be (hS : Setup θ θ) {χ t : ℝ} (ht0 : 0 ≤ t) (htχ : t ≤ χ)
    (hχθ : χ ≤ θ) {p : ℝ²} (ha : supportFn K (al θ t) - 1 ≤ ⟪p, u (al θ t)⟫)
    (hb : ⟪p, u (be t)⟫ < supportFn K (be t) - 1) :
    ⟪p, u (be χ)⟫ ≤ ⟪innerC θ K t, u (be χ)⟫ := by
  have hsn := hS.sin_pos
  have hc1 : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  have hid := congrArg (fun w => ⟪p - innerC θ K t, w⟫) (sin_smul_u (al θ t) (be t) (be χ))
  simp only [inner_add_right, inner_smul_right, inner_sub_left,
    inner_innerC_u_al hsn.ne' hc1, inner_innerC_u_be hsn.ne' hc1] at hid
  rw [show be t - al θ t = θ by simp only [al, be]; ring,
    show be t - be χ = t - χ by simp only [be]; ring,
    show be χ - al θ t = θ + χ - t by simp only [al, be]; ring] at hid
  have h1 : sin (t - χ) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hS.θ_le, pi_pos])
  have h2 : 0 ≤ sin (θ + χ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hS.θ_pos]) (by linarith [hS.θ_le])
  nlinarith [mul_nonneg (neg_nonneg.2 h1)
      (by linarith : 0 ≤ ⟪p, u (al θ t)⟫ - (supportFn K (al θ t) - 1)),
    mul_nonneg h2 (by linarith : 0 ≤ supportFn K (be t) - 1 - ⟪p, u (be t)⟫)]

/-! ## The floor and the cut lines (Lemma 9.4.4) -/

theorem cornerL_one_self (θ : ℝ) (K : Set ℝ²) : cornerL θ θ K 1 = 0 := by
  have := inner_cornerL_u_al θ θ K
  rwa [al_self, inner_u_pi_div_two] at this

/-- `b(t) ≤ −(V_L)₁ sin t + cos t` (the mirror of `IsCapθ.supportFn_al_le`). -/
theorem IsCapθ.supportFn_be_le' (hS : Setup θ θ) (hK : IsCapθ θ θ K) {t : ℝ}
    (ht : t ∈ Icc 0 θ) : supportFn K (be t) ≤ -cornerL θ θ K 0 * sin t + cos t := by
  obtain ⟨c, hc, hc1⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (be t)
  rw [← hc1, inner_u_be]
  have h0 := hK.cornerL_le_coord hS hc
  have h1 := (hK.subset_Pθ hc).1.2
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, hS.θ_le, pi_pos])
  have hc' : 0 ≤ cos t :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, hS.θ_le]⟩
  nlinarith [mul_le_mul_of_nonneg_right h0 hs, mul_le_mul_of_nonneg_right h1 hc']

theorem IsCapθ.exists_top_one {ω : ℝ} (hK : IsCapθ θ ω K) : ∃ z ∈ K, z 1 = 1 := by
  obtain ⟨z, hz, hz1⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (π / 2)
  exact ⟨z, hz, by rwa [inner_u_pi_div_two, hK.supp_top] at hz1⟩

/-- A line `⟪x, u_ψ⟫ = c` meeting the floor strictly between `V_L` and `V_R` contains a point of
`K` of positive height (proof of Theorem 9.4.7: the cap has interior). -/
theorem exists_mem_line_pos (hS : Setup θ θ) (hK : IsCapθ θ θ K) {ψ c : ℝ} (hk : cos ψ ≠ 0)
    (hL : cornerL θ θ K 0 < c / cos ψ) (hR : c / cos ψ < cornerR θ K 0) :
    ∃ p ∈ K, ⟪p, u ψ⟫ = c ∧ 0 < p 1 := by
  obtain ⟨z, hz, hz1⟩ := hK.exists_top_one
  set Z := ⟪z, u ψ⟫
  set F : ℝ → ℝ := fun x => (c - x * Z) / ((1 - x) * cos ψ)
  have hFc : ContinuousAt F 0 := by
    refine (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const) ?_
    simpa using hk
  have hF0 : F 0 = c / cos ψ := by simp [F]
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ),
      F x ∈ Ioo (cornerL θ θ K 0) (cornerR θ K 0) ∧ x ∈ Ioo 0 1 :=
    ((hFc.tendsto.eventually (by rw [hF0]; exact Ioo_mem_nhds hL hR)).filter_mono
      nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨x, ⟨hF1, hF2⟩, hx0, hx1⟩ := hev.exists
  set P : ℝ² := !₂[F x, 0]
  have hP0 : P 0 = F x := by simp [P]
  have hP1 : P 1 = 0 := by simp [P]
  have hPK : P ∈ K := hK.convex.segment_subset (hK.cornerL_mem hS) (hK.cornerR_mem hS)
    (mem_segment_of_floor (cornerL_one_self θ K) (cornerR_one θ K) hP1 hF1.le hF2.le)
  have hx1' : 1 - x ≠ 0 := by linarith
  refine ⟨x • z + (1 - x) • P, hK.convex hz hPK hx0.le (by linarith) (by ring), ?_, ?_⟩
  · rw [inner_add_left, inner_smul_left, inner_smul_left, inner_eq P, hP0, hP1, u_coord_zero]
    simp only [RCLike.conj_to_real, F, zero_mul, add_zero]
    field_simp
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz1, hP1]; linarith

/-! ## The surviving cut contacts -/

/-- The convex half-plane `{p | c ≤ ⟪p, w⟫}`. -/
theorem convex_le_inner (w : ℝ²) (c : ℝ) : Convex ℝ {p : ℝ² | c ≤ ⟪p, w⟫} := by
  intro x hx y hy a b ha hb hab
  have hx' : c ≤ ⟪x, w⟫ := hx
  have hy' : c ≤ ⟪y, w⟫ := hy
  show c ≤ ⟪a • x + b • y, w⟫
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]

/-- **The right cut contact** (proof of Theorem 9.4.7): the highest point of `K` on the cut line
`b^R_K` lies in every `H^b_K(t)`, `t ∈ [φ, θ]`. -/
theorem exists_cut_contact_B (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hK : IsInjCapθ θ φ K) (hN : nicheθ θ θ K ⊆ K) :
    ∃ p ∈ K, ⟪p, u (al θ φ)⟫ = supportFn K (al θ φ) - 1 ∧ ∀ t ∈ Icc φ θ, p ∈ hpB θ K t := by
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcθ : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  have hcos : cos (al θ φ) = sin (θ - φ) := cos_al θ φ
  have hW := hK.width
  unfold WidthCond at hW
  have hb := hC.supportFn_be_le' hS (t := θ - φ) ⟨by linarith, by linarith⟩
  have ha := hC.supportFn_al_le hS (t := φ) ⟨hφ0.le, by linarith⟩
  have hc1 : cos (θ - φ) < 1 := by
    nlinarith [sin_sq_add_cos_sq (θ - φ), cos_le_one (θ - φ)]
  have hcχ : 0 ≤ cos (θ - φ) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  obtain ⟨p0, hp0K, hp0L, hp0pos⟩ := exists_mem_line_pos hS hC (ψ := al θ φ)
    (c := supportFn K (al θ φ) - 1) (by rw [hcos]; exact hsχ.ne')
    (by rw [hcos, lt_div_iff₀ hsχ]; nlinarith) (by rw [hcos, div_lt_iff₀ hsχ]; nlinarith)
  set S := K ∩ {x : ℝ² | ⟪x, u (al θ φ)⟫ = supportFn K (al θ φ) - 1}
  have hSc : IsCompact S := hC.isCompact.inter_right
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨p, hpS, hmax⟩ := hSc.exists_isMaxOn ⟨p0, hp0K, hp0L⟩
    (by fun_prop : Continuous fun x : ℝ² => x 1).continuousOn
  have hpL : ⟪p, u (al θ φ)⟫ = supportFn K (al θ φ) - 1 := hpS.2
  have hp1 : 0 < p 1 := hp0pos.trans_le (isMaxOn_iff.1 hmax _ ⟨hp0K, hp0L⟩)
  refine ⟨p, hpS.1, hpL, fun t ht => ?_⟩
  show supportFn K (al θ t) - 1 ≤ ⟪p, u (al θ t)⟫
  by_contra hlt
  push Not at hlt
  rcases ht.1.lt_or_eq with hφt | heq
  swap
  · rw [← heq] at hlt; linarith
  rcases ht.2.lt_or_eq with htθ | heq
  swap
  · rw [heq, al_self, hC.supp_top, inner_u_pi_div_two] at hlt; linarith
  by_cases hbt : supportFn K (be t) - 1 ≤ ⟪p, u (be t)⟫
  · have h1 := inner_le_of_cone_al (K := K) hS hφ0.le hφt.le htθ.le hbt hlt
    have h2 := hK.inj.strictAntiOn_innerC_al hC hS hφ0 (by linarith) ⟨le_rfl, by linarith⟩
      ⟨hφt.le, htθ.le⟩ hφt
    have h3 := inner_innerC_u_al hS.sin_pos.ne' hcθ K φ
    simp only at h2
    linarith
  · push Not at hbt
    set U := {x : ℝ² | 0 < x 1} ∩ wedgeS θ K t
    have hUo : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_hpLt _ _).inter (isOpen_hpLt _ _))
    have hpU : p ∈ U := ⟨hp1, hlt, hbt⟩
    have hUK : U ⊆ K := fun x hx => hN
      ⟨⟨hx.1.le, by rw [al_self, inner_u_pi_div_two]; exact hx.1.le⟩,
      mem_iUnion₂.2 ⟨t, ⟨hφ0.trans hφt, htθ⟩, hx.2⟩⟩
    have hT : Tendsto (fun ε : ℝ => p + ε • v (al θ φ)) (𝓝 0) (𝓝 p) := by
      exact (by fun_prop : Continuous fun ε : ℝ => p + ε • v (al θ φ)).tendsto' 0 p (by simp)
    obtain ⟨ε, hεU, hε0⟩ := (((hT.eventually (hUo.mem_nhds hpU)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hmem : p + ε • v (al θ φ) ∈ S := ⟨hUK hεU, by
      show _ = _
      rw [inner_add_left, inner_smul_left, inner_v_u, mul_zero, add_zero]; exact hpL⟩
    have := isMaxOn_iff.1 hmax _ hmem
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_al_one] at this
    nlinarith [mul_pos (mem_Ioi.1 hε0) hsχ]

/-- **The left cut contact** (proof of Theorem 9.4.7): the highest point of `K` on the cut line
`d^L_K` lies in every `H^d_K(t)`, `t ∈ [0, θ − φ]`. -/
theorem exists_cut_contact_D (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hK : IsInjCapθ θ φ K) (hN : nicheθ θ θ K ⊆ K) :
    ∃ p ∈ K, ⟪p, u (be (θ - φ))⟫ = supportFn K (be (θ - φ)) - 1 ∧
      ∀ t ∈ Icc 0 (θ - φ), p ∈ hpD K t := by
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcθ : 1 + cos θ ≠ 0 :=
    by linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hS.θ_pos], hS.θ_le⟩]
  have hcos : cos (be (θ - φ)) = -sin (θ - φ) := by simp only [be]; rw [cos_add_pi_div_two]
  have hW := hK.width
  unfold WidthCond at hW
  have hb := hC.supportFn_be_le' hS (t := θ - φ) ⟨by linarith, by linarith⟩
  have ha := hC.supportFn_al_le hS (t := φ) ⟨hφ0.le, by linarith⟩
  have hc1 : cos (θ - φ) < 1 := by
    nlinarith [sin_sq_add_cos_sq (θ - φ), cos_le_one (θ - φ)]
  have hcχ : 0 ≤ cos (θ - φ) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hns : -sin (θ - φ) < 0 := by linarith
  obtain ⟨p0, hp0K, hp0L, hp0pos⟩ := exists_mem_line_pos hS hC (ψ := be (θ - φ))
    (c := supportFn K (be (θ - φ)) - 1) (by rw [hcos]; exact hns.ne)
    (by rw [hcos, lt_div_iff_of_neg hns]; nlinarith)
    (by rw [hcos, div_lt_iff_of_neg hns]; nlinarith)
  set S := K ∩ {x : ℝ² | ⟪x, u (be (θ - φ))⟫ = supportFn K (be (θ - φ)) - 1}
  have hSc : IsCompact S := hC.isCompact.inter_right
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨p, hpS, hmax⟩ := hSc.exists_isMaxOn ⟨p0, hp0K, hp0L⟩
    (by fun_prop : Continuous fun x : ℝ² => x 1).continuousOn
  have hpL : ⟪p, u (be (θ - φ))⟫ = supportFn K (be (θ - φ)) - 1 := hpS.2
  have hp1 : 0 < p 1 := hp0pos.trans_le (isMaxOn_iff.1 hmax _ ⟨hp0K, hp0L⟩)
  refine ⟨p, hpS.1, hpL, fun t ht => ?_⟩
  show supportFn K (be t) - 1 ≤ ⟪p, u (be t)⟫
  by_contra hlt
  push Not at hlt
  rcases ht.2.lt_or_eq with htχ | heq
  swap
  · rw [heq] at hlt; linarith
  rcases ht.1.lt_or_eq with ht0 | heq
  swap
  · rw [← heq, be_zero, hC.supp_top, inner_u_pi_div_two] at hlt; linarith
  by_cases hat : supportFn K (al θ t) - 1 ≤ ⟪p, u (al θ t)⟫
  · have h1 := inner_le_of_cone_be (K := K) hS ht0.le htχ.le (by linarith) hat hlt
    have h2 := hK.inj.strictMonoOn_innerC_be hC hS hφ0 (by linarith) ⟨ht0.le, htχ.le⟩
      ⟨by linarith, le_rfl⟩ htχ
    have h3 := inner_innerC_u_be hS.sin_pos.ne' hcθ K (θ - φ)
    simp only at h2
    linarith
  · push Not at hat
    set U := {x : ℝ² | 0 < x 1} ∩ wedgeS θ K t
    have hUo : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_hpLt _ _).inter (isOpen_hpLt _ _))
    have hpU : p ∈ U := ⟨hp1, hat, hlt⟩
    have hUK : U ⊆ K := fun x hx => hN
      ⟨⟨hx.1.le, by rw [al_self, inner_u_pi_div_two]; exact hx.1.le⟩,
      mem_iUnion₂.2 ⟨t, ⟨ht0, by linarith⟩, hx.2⟩⟩
    have hT : Tendsto (fun ε : ℝ => p - ε • v (be (θ - φ))) (𝓝 0) (𝓝 p) := by
      exact (by fun_prop : Continuous fun ε : ℝ => p - ε • v (be (θ - φ))).tendsto' 0 p
        (by simp)
    obtain ⟨ε, hεU, hε0⟩ := (((hT.eventually (hUo.mem_nhds hpU)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hmem : p - ε • v (be (θ - φ)) ∈ S := ⟨hUK hεU, by
      show _ = _
      rw [inner_sub_left, inner_smul_left, inner_v_u, mul_zero, sub_zero]; exact hpL⟩
    have := isMaxOn_iff.1 hmax _ hmem
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one, hcos] at this
    nlinarith [mul_pos (mem_Ioi.1 hε0) hsχ]

/-! ## Theorem 9.4.7 -/

theorem isClosed_hpB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : IsClosed (hpB θ K t) :=
  isClosed_le continuous_const (continuous_id.inner continuous_const)

theorem isClosed_hpD (K : Set ℝ²) (t : ℝ) : IsClosed (hpD K t) :=
  isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- **Theorem 9.4.7.** If `K ∈ K^i_θ` and `N(K) ⊆ K`, then `(K, B_K, D_K) ∈ L_θ`. -/
theorem thm947 : Thm947 := by
  intro θ φ K hθ0 hθ1 hφ0 hφθ hK hN
  have hS := Setup.self hθ0 hθ1
  have hC := hK.isCap
  obtain ⟨pB, hpBK, hpBL, hpBw⟩ := exists_cut_contact_B hθ0 hθ1 hφ0 hφθ hK hN
  obtain ⟨pD, hpDK, hpDL, hpDw⟩ := exists_cut_contact_D hθ0 hθ1 hφ0 hφθ hK hN
  -- the floor contacts `V_R ∈ B_K` and `V_L ∈ D_K`
  have hVR : ∀ t ∈ Icc φ θ, cornerR θ K ∈ hpB θ K t := fun t ht => by
    show supportFn K (al θ t) - 1 ≤ ⟪cornerR θ K, u (al θ t)⟫
    have := hC.supportFn_al_le hS ⟨hφ0.le.trans ht.1, ht.2⟩
    rw [inner_cornerR_u_al]; linarith [cos_le_one (θ - t)]
  have hVL : ∀ t ∈ Icc 0 (θ - φ), cornerL θ θ K ∈ hpD K t := fun t ht => by
    show supportFn K (be t) - 1 ≤ ⟪cornerL θ θ K, u (be t)⟫
    have := hC.supportFn_be_le' hS ⟨ht.1, by linarith [ht.2]⟩
    rw [inner_u_be, cornerL_one_self]; linarith [cos_le_one t]
  have hRB : cornerR θ K ∈ Bcut θ φ K := ⟨hC.cornerR_mem hS, mem_iInter₂.2 hVR⟩
  have hLD : cornerL θ θ K ∈ Dcut θ φ K := ⟨hC.cornerL_mem hS, mem_iInter₂.2 hVL⟩
  have hpB' : pB ∈ Bcut θ φ K := ⟨hpBK, mem_iInter₂.2 hpBw⟩
  have hpD' : pD ∈ Dcut θ φ K := ⟨hpDK, mem_iInter₂.2 hpDw⟩
  have hBc : IsCompact (Bcut θ φ K) :=
    hC.isCompact.inter_right (isClosed_biInter fun t _ => isClosed_hpB θ K t)
  have hDc : IsCompact (Dcut θ φ K) :=
    hC.isCompact.inter_right (isClosed_biInter fun t _ => isClosed_hpD K t)
  have hBconv : Convex ℝ (Bcut θ φ K) :=
    hC.convex.inter (convex_iInter₂ fun t _ => convex_le_inner _ _)
  have hDconv : Convex ℝ (Dcut θ φ K) :=
    hC.convex.inter (convex_iInter₂ fun t _ => convex_le_inner _ _)
  have wallB : ∀ t ∈ Icc φ θ, supportFn K (al θ t) + supportFn (Bcut θ φ K) (al θ t + π) ≤ 1 := by
    intro t ht
    have : supportFn (Bcut θ φ K) (al θ t + π) ≤ 1 - supportFn K (al θ t) :=
      (supportFn_le_iff hBc ⟨_, hRB⟩ _ _).2 fun x hx => by
        have h1 : supportFn K (al θ t) - 1 ≤ ⟪x, u (al θ t)⟫ := (mem_iInter₂.1 hx.2) t ht
        rw [u_add_pi, inner_neg_right]; linarith
    linarith
  have wallD : ∀ t ∈ Icc 0 (θ - φ), supportFn K (be t) + supportFn (Dcut θ φ K) (be t + π) ≤ 1 := by
    intro t ht
    have : supportFn (Dcut θ φ K) (be t + π) ≤ 1 - supportFn K (be t) :=
      (supportFn_le_iff hDc ⟨_, hLD⟩ _ _).2 fun x hx => by
        have h1 : supportFn K (be t) - 1 ≤ ⟪x, u (be t)⟫ := (mem_iInter₂.1 hx.2) t ht
        rw [u_add_pi, inner_neg_right]; linarith
    linarith
  refine
    { injCap := hK
      body_B := ⟨hBconv, hBc, ⟨_, hRB⟩⟩
      body_D := ⟨hDconv, hDc, ⟨_, hLD⟩⟩
      B_sub := inter_subset_left
      D_sub := inter_subset_left
      wallB := wallB
      wallB_left := ?_
      wallB_right := ?_
      wallD := wallD
      wallD_left := ?_
      wallD_right := ?_ }
  · refine le_antisymm (wallB φ ⟨le_rfl, by linarith⟩) ?_
    have := le_supportFn hBc hpB' (al θ φ + π)
    rw [u_add_pi, inner_neg_right, hpBL] at this
    linarith
  · refine le_antisymm (wallB θ ⟨by linarith, le_rfl⟩) ?_
    have := le_supportFn hBc hRB (al θ θ + π)
    rw [u_add_pi, inner_neg_right, al_self, inner_u_pi_div_two, cornerR_one] at this
    rw [al_self, hC.supp_top]
    linarith
  · refine le_antisymm (wallD 0 ⟨le_rfl, by linarith⟩) ?_
    have := le_supportFn hDc hLD (be 0 + π)
    rw [u_add_pi, inner_neg_right, be_zero, inner_u_pi_div_two, cornerL_one_self] at this
    rw [be_zero, hC.supp_top]
    linarith
  · refine le_antisymm (wallD (θ - φ) ⟨by linarith, le_rfl⟩) ?_
    have := le_supportFn hDc hpD' (be (θ - φ) + π)
    rw [u_add_pi, inner_neg_right, hpDL] at this
    linarith

end AngledSofa.Acute
