import SofaProof.Acute.Interfaces
import SofaProof.Acute.CapNiche
import Sofa.ConcaveQ

/-!
# Proposition 7.3.2: from the measure bounds to `DensityBounds`

The proof of Proposition 7.3.2 has two steps. The first, "Limit of the side bounds", gives the
two measure bounds `dσ^α_K ≤ k_θ(g⁺) dt` on `[0, ω)` and `dσ^β_K ≤ k_θ(f⁻) dt` on `(0, ω]`
(from Proposition 7.2.3 and Lemma 7.3.1). This is `Prop732Sigma`. The second ("Consequences"
and "End values") derives the remaining conclusions. This file proves the second step
(`SigmaBounds.densityBounds`), and so reduces `Prop732` to `Prop732Sigma` (`prop732_of`).

* `SigmaBounds θ ω K`: the two measure bounds.
* `IsCapθ.armFm_zero`, `IsCapθ.armGp_end`: the end values `f(0) = g(ω) = 1/s`.
* `SigmaBounds.edgeLength_al/_be`: no atoms on `α([0, ω))` and `β((0, ω])`.
* `SigmaBounds.hasDerivWithinAt_outerC`: Lemma 7.1.1, `y' = (g v_α + f v_β)/s` on `[0, ω]`.
* `SigmaBounds.lipschitzOnWith_armFm/_armGp`: `f, g` are Lipschitz on `[0, ω]` (the density is
  bounded), hence absolutely continuous.
* `SigmaBounds.deriv_f_ge`, `SigmaBounds.deriv_g_ge`: Lemma 7.1.4 in inequality form,
  `f' ≥ c f/s + m_θ(g)` and `−g' ≥ c g/s + m_θ(f)` wherever `f`, `g` are differentiable. The
  proof compares right (left) difference quotients with the density bound; no Radon-Nikodym
  derivative is needed.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ} {K : Set ℝ²}

/-- The measure bounds of Proposition 7.3.2: `dσ^α_K = ρ_α dt` with `ρ_α ≤ k_θ(g⁺)` on `[0, ω)`,
and `dσ^β_K = ρ_β dt` with `ρ_β ≤ k_θ(f⁻)` on `(0, ω]`. -/
structure SigmaBounds (θ ω : ℝ) (K : Set ℝ²) : Prop where
  sigma_al_le : (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) ≤
    (volume.restrict (Ico (π / 2 - θ) (al θ ω))).withDensity
      fun φ => ENNReal.ofReal (kθ θ (armGp θ K (φ - (π / 2 - θ))))
  sigma_be_le : (sigmaK K).restrict (Ioc (π / 2) (be ω)) ≤
    (volume.restrict (Ioc (π / 2) (be ω))).withDensity
      fun φ => ENNReal.ofReal (kθ θ (armFm θ K (φ - π / 2)))

/-- **Proposition 7.3.2**, the measure bounds ("Limit of the side bounds", from Proposition 7.2.3
and Lemma 7.3.1, and reflection). -/
def Prop732Sigma : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsDefectLimit θ ω K → SigmaBounds θ ω K

/-- Two points on a common line with normal `u φ` differ by a multiple of `v φ`. -/
theorem sub_eq_smul_v {p q : ℝ²} {φ : ℝ} (h : ⟪p, u φ⟫ = ⟪q, u φ⟫) :
    p - q = ⟪p - q, v φ⟫ • v φ := by
  conv_lhs => rw [decomp_u_v φ (p - q)]
  rw [inner_sub_left, h, sub_self, zero_smul, zero_add]

/-- **End values** (proof of Proposition 7.3.2): `f(0) = 1/s`. -/
theorem IsCapθ.armFm_zero (hs : Setup θ ω) (hK : IsCapθ θ ω K) : armFm θ K 0 = 1 / sin θ := by
  have hsn := hs.sin_pos
  set φ := al θ 0
  set cR := cornerR θ K
  have hcR : cR ∈ K := hK.cornerR_mem hs
  have hcRu : ⟪cR, u φ⟫ = supportFn K φ := by
    simp only [cR, φ, inner_cornerR_u_al, cornerR_zero, sub_zero]; field_simp
  have hv1 : v φ 1 = sin θ := by simp only [φ, v_al_one, sub_zero]
  have h1 : edgeMin K φ ≤ ⟪cR, v φ⟫ := edgeMin_le_inner_v hK.isCompact ⟨hcR, hcRu⟩
  have h2 : ⟪cR, v φ⟫ ≤ edgeMin K φ := by
    set p := vtxM K φ
    have hp : p ∈ K := vtxM_mem hK.isCompact hK.nonempty φ
    have hpu : ⟪p, u φ⟫ = ⟪cR, u φ⟫ := by rw [inner_vtxM_u, hcRu]
    have he := congrArg (fun x : ℝ² => x 1) (sub_eq_smul_v hpu)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv1, cR, cornerR_one,
      sub_zero] at he
    have hp1 : 0 ≤ p 1 := by
      have := le_supportFn hK.isCompact hp (3 * π / 2)
      rw [hK.supp_floor, inner_u_three_pi_div_two] at this; linarith
    rw [inner_sub_left, inner_vtxM_v] at he
    have : 0 ≤ edgeMin K φ - ⟪cR, v φ⟫ := by
      by_contra hn; push Not at hn; nlinarith
    linarith
  have hy : ⟪outerC θ K 0, u φ⟫ = ⟪cR, u φ⟫ := by rw [inner_outerC_u_al hsn.ne', hcRu]
  have he := congrArg (fun x : ℝ² => x 1) (sub_eq_smul_v hy)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv1, cR, cornerR_one,
    sub_zero] at he
  have hy1 : outerC θ K 0 1 = 1 := by
    have := inner_outerC_u_be hsn.ne' K 0
    rwa [show be 0 = π / 2 by simp [be], inner_u_pi_div_two, hK.supp_top] at this
  rw [hy1, inner_sub_left] at he
  rw [armFm, inner_sub_left, inner_vtxM_v, le_antisymm h1 h2, eq_div_iff hsn.ne']
  linarith

/-- **End values** (proof of Proposition 7.3.2): `g(ω) = 1/s`. -/
theorem IsCapθ.armGp_end (hs : Setup θ ω) (hK : IsCapθ θ ω K) : armGp θ K ω = 1 / sin θ := by
  have hsn := hs.sin_pos
  set φ := be ω
  set L := cornerL θ ω K
  have hL : L ∈ K := hK.cornerL_mem hs
  have hLu : ⟪L, u φ⟫ = supportFn K φ := by
    simp only [L, φ, cornerL, inner_mirrorθ_u']
    rw [show al θ ω + π / 2 - be ω = al θ 0 by simp only [al, be]; ring, inner_cornerR_u_al,
      cornerR_zero, sub_zero, (supportFn_mirrorθ_al_be (ω := ω) K 0).1, sub_zero]
    field_simp
  have hLa : ⟪L, u (al θ ω)⟫ = 0 := inner_cornerL_u_al θ ω K
  have hva : ⟪v φ, u (al θ ω)⟫ = -sin θ := inner_v_be_u_al θ ω
  have h1 : ⟪L, v φ⟫ ≤ edgeMax K φ := inner_v_le_edgeMax hK.isCompact ⟨hL, hLu⟩
  have h2 : edgeMax K φ ≤ ⟪L, v φ⟫ := by
    set p := vtxP K φ
    have hp : p ∈ K := vtxP_mem hK.isCompact hK.nonempty φ
    have hpu : ⟪p, u φ⟫ = ⟪L, u φ⟫ := by rw [inner_vtxP_u, hLu]
    have he := congrArg (fun x : ℝ² => ⟪x, u (al θ ω)⟫) (sub_eq_smul_v hpu)
    simp only [inner_sub_left, inner_smul_left, hva, hLa, RCLike.conj_to_real, sub_zero] at he
    have hpv : ⟪p, v φ⟫ = edgeMax K φ := inner_vtxP_v K φ
    rw [hpv] at he
    have hp0 : 0 ≤ ⟪p, u (al θ ω)⟫ := by
      have := le_supportFn hK.isCompact hp (al θ ω + π)
      rw [hK.supp_end_pi, u_add_pi, inner_neg_right] at this; linarith
    have : 0 ≤ ⟪L, v φ⟫ - edgeMax K φ := by
      by_contra hn; push Not at hn; nlinarith
    linarith
  have hy : ⟪L, u φ⟫ = ⟪outerC θ K ω, u φ⟫ := by rw [inner_outerC_u_be hsn.ne', hLu]
  have he := congrArg (fun x : ℝ² => ⟪x, u (al θ ω)⟫) (sub_eq_smul_v hy)
  simp only [inner_sub_left, inner_smul_left, hva, hLa, RCLike.conj_to_real,
    inner_outerC_u_al hsn.ne', hK.supp_end] at he
  rw [armGp, inner_sub_left, inner_vtxP_v, le_antisymm h2 h1, eq_div_iff hsn.ne']
  linarith

/-! ## A priori bounds -/

theorem Λ_le (x : ℝ) : Λ x ≤ |x| + 1 := by
  unfold Λ; apply max_le <;> linarith [abs_nonneg x]

theorem kθ_le_of_abs_le (hθ : 0 < sin θ) {x B : ℝ} (hx : |x| ≤ B) :
    kθ θ x ≤ (B + |tan (θ / 2)|) / sin θ + 1 := by
  refine (Λ_le _).trans ?_
  rw [abs_div, abs_of_pos hθ]
  gcongr
  exact (abs_sub _ _).trans (by gcongr)

theorem norm_outerC_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : ‖outerC θ K t‖ ≤ 2 * R / sin θ := by
  rw [outerC, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hθ]
  have h1 := abs_supportFn_le hK hne hR (be t)
  have h2 := abs_supportFn_le hK hne hR (al θ t)
  have : ‖supportFn K (be t) • v (al θ t) - supportFn K (al θ t) • v (be t)‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_v, norm_v, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
  rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left this (by positivity)

theorem abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem abs_inner_v_le (w : ℝ²) (φ : ℝ) : |⟪w, v φ⟫| ≤ ‖w‖ := by
  have := abs_real_inner_le_norm w (v φ); rwa [norm_v, mul_one] at this

theorem abs_armFm_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : |armFm θ K t| ≤ 2 * R / sin θ + R := by
  refine (abs_inner_v_le _ _).trans ((norm_sub_le _ _).trans ?_)
  linarith [norm_outerC_le hθ hK hne hR t, hR _ (vtxM_mem hK hne (al θ t))]

theorem abs_armGp_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : |armGp θ K t| ≤ 2 * R / sin θ + R := by
  refine (abs_inner_v_le _ _).trans ((norm_sub_le _ _).trans ?_)
  linarith [norm_outerC_le hθ hK hne hR t, hR _ (vtxP_mem hK hne (be t))]

/-- `‖v⁺(b) − v⁺(a)‖ ≤ σ_K((a, b])` (from Baek's Theorem 5.2.2). -/
theorem norm_vtxP_sub_le (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a ≤ b) :
    ‖vtxP K b - vtxP K a‖ ≤ (sigmaK K (Ioc a b)).toReal := by
  rw [vtxP_sub_eq_setIntegral hK hne hab]
  have := norm_setIntegral_le_of_norm_le_const (μ := sigmaK K) (s := Ioc a b) (f := v) (C := 1)
    (lt_top_iff_ne_top.2 (sigmaK_Ioc_ne_top hK hne a b)) (fun x _ => (norm_v x).le)
  simpa [Measure.real] using this

/-- A density bound `σ|_S ≤ F · Leb|_S` with `F ≤ M` on `A ⊆ S` gives `σ(A) ≤ M · |A|`. -/
theorem measure_le_of_withDensity_le {σ : Measure ℝ} {S A : Set ℝ} {F : ℝ → ℝ≥0∞}
    (h : σ.restrict S ≤ (volume.restrict S).withDensity F) (hA : MeasurableSet A) (hAS : A ⊆ S)
    {M : ℝ} (hF : ∀ x ∈ A, F x ≤ ENNReal.ofReal M) : σ A ≤ ENNReal.ofReal M * volume A := by
  have h1 : σ A = σ.restrict S A := by rw [Measure.restrict_apply hA, inter_eq_left.2 hAS]
  rw [h1]
  refine (Measure.le_iff'.1 h A).trans ?_
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_left.2 hAS]
  calc ∫⁻ x in A, F x ≤ ∫⁻ _ in A, ENNReal.ofReal M := setLIntegral_mono measurable_const hF
    _ = _ := setLIntegral_const _ _

/-- A real function with `|F t − F s| ≤ C (t − s)` for `s ≤ t` in `S` is Lipschitz on `S`. -/
theorem lipschitzOnWith_of_le {F : ℝ → ℝ} {S : Set ℝ} {C : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → |F t - F s| ≤ C * (t - s)) :
    LipschitzOnWith (Real.toNNReal C) F S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub]
    exact (h x hx y hy hxy).trans (by gcongr; exact Real.le_coe_toNNReal C)
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact (h y hy x hx hxy).trans (by gcongr; exact Real.le_coe_toNNReal C)

theorem norm_v_sub_le (a b : ℝ) : ‖v b - v a‖ ≤ |b - a| := by
  have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := v) (f' := fun t => -u t) (C := 1) (fun t _ => (hasDerivAt_v t).hasDerivWithinAt)
    (fun t _ => by rw [norm_neg, norm_u]) (mem_univ a) (mem_univ b)
  rwa [one_mul, Real.norm_eq_abs] at this

/-- Right slopes bounded by `M` force the derivative to be `≤ M`. -/
theorem le_of_hasDerivAt_right {D : ℝ → ℝ} {t D' M : ℝ} (hD : HasDerivAt D D' t) (h0 : D t = 0)
    (hM : ∀ᶠ τ in 𝓝[>] t, D τ ≤ M * (τ - t)) : D' ≤ M := by
  have hT := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).1
    hD.hasDerivWithinAt
  refine le_of_tendsto hT ?_
  filter_upwards [hM, self_mem_nhdsWithin] with τ hτ hτt
  have hpos : 0 < τ - t := sub_pos.2 hτt
  rw [slope_def_field, h0, sub_zero, div_le_iff₀ hpos]; exact hτ

/-- Left slopes bounded by `M` force the derivative to be `≤ M`. -/
theorem le_of_hasDerivAt_left {D : ℝ → ℝ} {t D' M : ℝ} (hD : HasDerivAt D D' t) (h0 : D t = 0)
    (hM : ∀ᶠ τ in 𝓝[<] t, M * (τ - t) ≤ D τ) : D' ≤ M := by
  have hT := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t from lt_irrefl t)).1
    hD.hasDerivWithinAt
  refine le_of_tendsto hT ?_
  filter_upwards [hM, self_mem_nhdsWithin] with τ hτ hτt
  have hneg : τ - t < 0 := sub_neg.2 hτt
  rw [slope_def_field, h0, sub_zero, div_le_iff_of_neg hneg]; exact hτ

theorem continuous_kθ (θ : ℝ) : Continuous (kθ θ) := by
  unfold kθ; exact continuous_Λ.comp (by fun_prop)

theorem kθ_nonneg (θ x : ℝ) : 0 ≤ kθ θ x := (Λ_pos _).le

/-- Near an interior point `t` where `F` is continuous, `k_θ ∘ F < k_θ(F t) + ε` on a whole
interval `(t − δ, t + δ)`. -/
theorem exists_kθ_lt {F : ℝ → ℝ} {t ε : ℝ} (hF : ContinuousAt F t) (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ, |σ - t| < δ → kθ θ (F σ) < kθ θ (F t) + ε := by
  have hT : Tendsto (fun σ => kθ θ (F σ)) (𝓝 t) (𝓝 (kθ θ (F t))) :=
    ((continuous_kθ θ).tendsto _).comp hF
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_lt_const
    (show kθ θ (F t) < kθ θ (F t) + ε by linarith))
  exact ⟨δ, hδ, fun σ hσ => hδ' (by rwa [Real.dist_eq])⟩


/-- A function Lipschitz on `[0, ω]` is differentiable at almost every point of `(0, ω)`. -/
theorem ae_differentiableAt_of_lipschitzOnWith {F : ℝ → ℝ} {C : NNReal}
    (hC : LipschitzOnWith C F (Icc 0 ω)) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 ω → DifferentiableAt ℝ F t := by
  filter_upwards [(hC.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem_real]
    with t ht hmem
  exact (ht hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)

/-! ## Lemma 7.1.1 without atoms -/

section NoAtoms

/-- `a(t) = h_K(α(t))` has derivative `c⁻_α(t) · v_α = edgeMin` on `[0, ω]`. -/
theorem hasDerivWithinAt_suppA (hKc : IsCompact K) (hne : K.Nonempty)
    (hα : ∀ t ∈ Ico 0 ω, edgeLength K (al θ t) = 0) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    HasDerivWithinAt (fun s => supportFn K (al θ s)) (edgeMin K (al θ t)) (Icc 0 ω) t := by
  have hL := hasDerivWithinAt_Iio_iff_Iic.1
      (hasDerivWithinAt_supportFn_Iio hKc hne (al θ t))
  have hcomp : HasDerivWithinAt (fun s => al θ s) 1 (Icc 0 ω) t := by
    simpa [al] using ((hasDerivAt_id t).add_const (π / 2 - θ)).hasDerivWithinAt
  rcases ht.2.lt_or_eq with hlt | heq
  · have hR := hasDerivWithinAt_Ioi_iff_Ici.1
      (hasDerivWithinAt_supportFn_Ioi hKc hne (al θ t))
    have he : edgeMax K (al θ t) = edgeMin K (al θ t) := by
      have := hα t ⟨ht.1, hlt⟩
      rw [edgeLength] at this; linarith
    rw [he] at hR
    have hA : HasDerivAt (supportFn K) (edgeMin K (al θ t)) (al θ t) := by
      have := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa [Function.comp_def] using hA.comp_hasDerivWithinAt t hcomp
  · have := hL.comp t hcomp (fun s hs => by simp only [al, mem_Iic]; linarith [hs.2, heq])
    simpa [Function.comp_def] using this

/-- `b(t) = h_K(β(t))` has derivative `c⁺_β(t) · v_β = edgeMax` on `[0, ω]`. -/
theorem hasDerivWithinAt_suppB (hKc : IsCompact K) (hne : K.Nonempty)
    (hβ : ∀ t ∈ Ioc 0 ω, edgeLength K (be t) = 0) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    HasDerivWithinAt (fun s => supportFn K (be s)) (edgeMax K (be t)) (Icc 0 ω) t := by
  have hR := hasDerivWithinAt_Ioi_iff_Ici.1
      (hasDerivWithinAt_supportFn_Ioi hKc hne (be t))
  have hcomp : HasDerivWithinAt (fun s => be s) 1 (Icc 0 ω) t := by
    simpa [be] using ((hasDerivAt_id t).add_const (π / 2)).hasDerivWithinAt
  rcases ht.1.lt_or_eq with hlt | heq
  · have hL := hasDerivWithinAt_Iio_iff_Iic.1
      (hasDerivWithinAt_supportFn_Iio hKc hne (be t))
    have he : edgeMin K (be t) = edgeMax K (be t) := by
      have := hβ t ⟨hlt, ht.2⟩
      rw [edgeLength] at this; linarith
    rw [he] at hL
    have hB : HasDerivAt (supportFn K) (edgeMax K (be t)) (be t) := by
      have := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa [Function.comp_def] using hB.comp_hasDerivWithinAt t hcomp
  · have := hR.comp t hcomp (fun s hs => by simp only [be, mem_Ici]; linarith [hs.1, heq])
    simpa [Function.comp_def] using this

/-- **Lemma 7.1.1** (with no atoms on `α([0, ω)) ∪ β((0, ω])`): the outer corner has derivative
`y' = (g v_α + f v_β)/s` on `[0, ω]`, with `f = f⁻`, `g = g⁺`. -/
theorem hasDerivWithinAt_outerC_of (hKc : IsCompact K) (hne : K.Nonempty)
    (hα : ∀ t ∈ Ico 0 ω, edgeLength K (al θ t) = 0)
    (hβ : ∀ t ∈ Ioc 0 ω, edgeLength K (be t) = 0) (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t))) (Icc 0 ω) t := by
  have hsn := hs.sin_pos
  have hA := hasDerivWithinAt_suppA hKc hne hα ht
  have hB := hasDerivWithinAt_suppB hKc hne hβ ht
  have hva : HasDerivWithinAt (fun s => v (al θ s)) (-u (al θ t)) (Icc 0 ω) t :=
    ((hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)).hasDerivWithinAt
  have hvb : HasDerivWithinAt (fun s => v (be s)) (-u (be t)) (Icc 0 ω) t :=
    ((hasDerivAt_v (be t)).comp_add_const t (π / 2)).hasDerivWithinAt
  have hy := ((hB.smul hva).sub (hA.smul hvb)).const_smul (sin θ)⁻¹
  refine hy.congr_deriv ?_
  congr 1
  refine eq_of_inner_u_eq_two (a := al θ t) (b := be t)
    (by rw [show be t - al θ t = θ by simp only [al, be]; ring]; exact hsn.ne') ?_ ?_
  · simp only [armGp, armFm, inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      inner_outerC_v_al hsn.ne', inner_outerC_v_be hsn.ne', inner_vtxP_v, inner_vtxM_v,
      inner_u_u, inner_v_u, inner_v_be_u_al, inner_u_be_u_al, RCLike.conj_to_real]
    field_simp
    ring
  · simp only [armGp, armFm, inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      inner_outerC_v_al hsn.ne', inner_outerC_v_be hsn.ne', inner_vtxP_v, inner_vtxM_v,
      inner_u_u, inner_v_u, inner_v_al_u_be, inner_u_al_u_be, RCLike.conj_to_real]
    field_simp
    ring

end NoAtoms

namespace SigmaBounds

variable (hK : IsCapθ θ ω K) (h : SigmaBounds θ ω K)
include hK h

theorem edgeLength_al {t : ℝ} (ht : t ∈ Ico 0 ω) : edgeLength K (al θ t) = 0 := by
  have hac : (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) ≪ volume :=
    (Measure.absolutelyContinuous_of_le h.sigma_al_le).trans
      ((withDensity_absolutelyContinuous _ _).trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
  have hmem : al θ t ∈ Ico (π / 2 - θ) (al θ ω) := by
    simp only [al, mem_Ico]; constructor <;> linarith [ht.1, ht.2]
  have h0 : (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) {al θ t} = 0 :=
    hac (Real.volume_singleton)
  rw [Measure.restrict_apply (measurableSet_singleton _),
    singleton_inter_of_mem hmem, sigmaK_singleton hK.isCompact hK.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
    (edgeLength_nonneg hK.isCompact hK.nonempty _)

theorem edgeLength_be {t : ℝ} (ht : t ∈ Ioc 0 ω) : edgeLength K (be t) = 0 := by
  have hac : (sigmaK K).restrict (Ioc (π / 2) (be ω)) ≪ volume :=
    (Measure.absolutelyContinuous_of_le h.sigma_be_le).trans
      ((withDensity_absolutelyContinuous _ _).trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
  have hmem : be t ∈ Ioc (π / 2) (be ω) := by
    simp only [be, mem_Ioc]; constructor <;> linarith [ht.1, ht.2]
  have h0 : (sigmaK K).restrict (Ioc (π / 2) (be ω)) {be t} = 0 :=
    hac (Real.volume_singleton)
  rw [Measure.restrict_apply (measurableSet_singleton _),
    singleton_inter_of_mem hmem, sigmaK_singleton hK.isCompact hK.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
    (edgeLength_nonneg hK.isCompact hK.nonempty _)

theorem hasDerivWithinAt_outerC (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    HasDerivWithinAt (outerC θ K)
      ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t))) (Icc 0 ω) t :=
  hasDerivWithinAt_outerC_of hK.isCompact hK.nonempty (fun _ hs' => h.edgeLength_al hK hs')
    (fun _ hs' => h.edgeLength_be hK hs') hs ht

theorem vtxM_al_eq {t : ℝ} (ht : t ∈ Ico 0 ω) : vtxM K (al θ t) = vtxP K (al θ t) := by
  have := vtxP_sub_vtxM K (al θ t)
  rw [h.edgeLength_al hK ht, zero_smul, sub_eq_zero] at this
  exact this.symm

/-- Lipschitz bound for `v⁺(β(t))` from the density bound on `σ_K` (proof of Proposition 7.3.2). -/
theorem norm_vtxP_be_sub_le {s t M : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ω) (hM0 : 0 ≤ M)
    (hM : ∀ τ ∈ Ioc s t, kθ θ (armFm θ K τ) ≤ M) :
    ‖vtxP K (be t) - vtxP K (be s)‖ ≤ M * (t - s) := by
  refine (norm_vtxP_sub_le hK.isCompact hK.nonempty (by simp only [be]; linarith)).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (by linarith)) ?_
  have h2 := measure_le_of_withDensity_le h.sigma_be_le measurableSet_Ioc
    (A := Ioc (be s) (be t))
    (fun φ hφ => by simp only [be, mem_Ioc] at hφ ⊢; constructor <;> linarith [hφ.1, hφ.2])
    (M := M) (fun φ hφ => ENNReal.ofReal_le_ofReal (hM _ (by
      simp only [be, mem_Ioc] at hφ ⊢; constructor <;> linarith [hφ.1, hφ.2])))
  rw [Real.volume_Ioc, ← ENNReal.ofReal_mul hM0] at h2
  convert h2 using 3; simp only [be]; ring

/-- Lipschitz bound for `v⁺(α(t))` on `[0, ω)` (proof of Proposition 7.3.2). -/
theorem norm_vtxP_al_sub_le {s t M : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht : t < ω) (hM0 : 0 ≤ M)
    (hM : ∀ τ ∈ Ioc s t, kθ θ (armGp θ K τ) ≤ M) :
    ‖vtxP K (al θ t) - vtxP K (al θ s)‖ ≤ M * (t - s) := by
  refine (norm_vtxP_sub_le hK.isCompact hK.nonempty (by simp only [al]; linarith)).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (by linarith)) ?_
  have h2 := measure_le_of_withDensity_le h.sigma_al_le measurableSet_Ioc
    (A := Ioc (al θ s) (al θ t))
    (fun φ hφ => by simp only [al, mem_Ioc, mem_Ico] at hφ ⊢; constructor <;> linarith [hφ.1, hφ.2])
    (M := M) (fun φ hφ => ENNReal.ofReal_le_ofReal (hM _ (by
      simp only [al, mem_Ioc] at hφ ⊢; constructor <;> linarith [hφ.1, hφ.2])))
  rw [Real.volume_Ioc, ← ENNReal.ofReal_mul hM0] at h2
  convert h2 using 3; simp only [al]; ring

/-- Lipschitz bound for `v⁻(α(t))` on `[0, ω]` (proof of Proposition 7.3.2). -/
theorem norm_vtxM_al_sub_le {s t M : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ω) (hM0 : 0 ≤ M)
    (hM : ∀ τ ∈ Ioc s t, kθ θ (armGp θ K τ) ≤ M) :
    ‖vtxM K (al θ t) - vtxM K (al θ s)‖ ≤ M * (t - s) := by
  rcases ht.lt_or_eq with ht' | heq
  · rw [h.vtxM_al_eq hK ⟨by linarith, ht'⟩, h.vtxM_al_eq hK ⟨hs0, by linarith⟩]
    exact h.norm_vtxP_al_sub_le hK hs0 hst ht' hM0 hM
  rcases hst.lt_or_eq with hst' | hst'
  · rw [h.vtxM_al_eq hK ⟨hs0, heq ▸ hst'⟩]
    have hal : Tendsto (al θ) (𝓝[<] t) (𝓝[<] (al θ t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (((continuous_add_const (π / 2 - θ)).tendsto t).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        simp only [al, mem_Iio] at hτ ⊢; linarith
    have hT := (((tendsto_vtxP_left hK.isCompact hK.nonempty (al θ t)).comp hal).sub_const
      (vtxP K (al θ s))).norm
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT hst'] with τ hτ
    refine (h.norm_vtxP_al_sub_le hK hs0 hτ.1.le (heq ▸ hτ.2) hM0
      fun σ hσ => hM σ ⟨hσ.1, hσ.2.trans hτ.2.le⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hM0
  · subst hst'; simp

theorem norm_outerC_sub_le (hS : Setup θ ω) {R : ℝ} (hR : ∀ p ∈ K, ‖p‖ ≤ R) {s t : ℝ}
    (hs' : s ∈ Icc 0 ω) (ht : t ∈ Icc 0 ω) :
    ‖outerC θ K t - outerC θ K s‖ ≤ (sin θ)⁻¹ * (2 * (2 * R / sin θ + R)) * ‖t - s‖ := by
  have hsn := hS.sin_pos
  refine (convex_Icc 0 ω).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => h.hasDerivWithinAt_outerC hK hS hx) (fun x _ => ?_) hs' ht
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_smul, norm_smul, norm_v, norm_v, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
  linarith [abs_armFm_le hsn hK.isCompact hK.nonempty hR x,
    abs_armGp_le hsn hK.isCompact hK.nonempty hR x]

/-- `f = armFm` is Lipschitz on `[0, ω]` (proof of Proposition 7.3.2). -/
theorem lipschitzOnWith_armFm (hS : Setup θ ω) :
    ∃ C, LipschitzOnWith C (armFm θ K) (Icc 0 ω) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK.isCompact hK.nonempty
  have hsn := hS.sin_pos
  have hM0 : 0 ≤ (2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 1 := by positivity
  refine ⟨_, lipschitzOnWith_of_le (C := (sin θ)⁻¹ * (2 * (2 * R / sin θ + R)) +
    (2 * R / sin θ + R) + ((2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 1))
    fun s hs' t ht hst => ?_⟩
  have hx := h.norm_vtxM_al_sub_le hK hs'.1 hst ht.2 hM0 fun τ _ =>
    kθ_le_of_abs_le hsn (abs_armGp_le hsn hK.isCompact hK.nonempty hR τ)
  have hy := h.norm_outerC_sub_le hK hS hR hs' ht
  have hv := norm_v_sub_le (al θ s) (al θ t)
  have hys : ‖outerC θ K s - vtxM K (al θ s)‖ ≤ 2 * R / sin θ + R :=
    (norm_sub_le _ _).trans (add_le_add (norm_outerC_le hsn hK.isCompact hK.nonempty hR s)
      (hR _ (vtxM_mem hK.isCompact hK.nonempty _)))
  have key : armFm θ K t - armFm θ K s =
      ⟪outerC θ K t - outerC θ K s, v (al θ t)⟫ +
      ⟪outerC θ K s - vtxM K (al θ s), v (al θ t) - v (al θ s)⟫ -
      ⟪vtxM K (al θ t) - vtxM K (al θ s), v (al θ t)⟫ := by
    simp only [armFm, inner_sub_left, inner_sub_right]; ring
  rw [key]
  have e1 := abs_inner_v_le (outerC θ K t - outerC θ K s) (al θ t)
  have e2 := abs_real_inner_le_norm (outerC θ K s - vtxM K (al θ s)) (v (al θ t) - v (al θ s))
  have e3 := abs_inner_v_le (vtxM K (al θ t) - vtxM K (al θ s)) (al θ t)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hy
  rw [show al θ t - al θ s = t - s by simp only [al]; ring,
    abs_of_nonneg (sub_nonneg.2 hst)] at hv
  have e2' : ‖outerC θ K s - vtxM K (al θ s)‖ * ‖v (al θ t) - v (al θ s)‖ ≤
      (2 * R / sin θ + R) * (t - s) :=
    mul_le_mul hys hv (norm_nonneg _) (by positivity)
  refine (abs_add_sub_le _ _ _).trans ?_
  nlinarith

/-- `g = armGp` is Lipschitz on `[0, ω]` (proof of Proposition 7.3.2). -/
theorem lipschitzOnWith_armGp (hS : Setup θ ω) :
    ∃ C, LipschitzOnWith C (armGp θ K) (Icc 0 ω) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK.isCompact hK.nonempty
  have hsn := hS.sin_pos
  have hM0 : 0 ≤ (2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 1 := by positivity
  refine ⟨_, lipschitzOnWith_of_le (C := (sin θ)⁻¹ * (2 * (2 * R / sin θ + R)) +
    (2 * R / sin θ + R) + ((2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 1))
    fun s hs' t ht hst => ?_⟩
  have hx := h.norm_vtxP_be_sub_le hK hs'.1 hst ht.2 hM0 fun τ _ =>
    kθ_le_of_abs_le hsn (abs_armFm_le hsn hK.isCompact hK.nonempty hR τ)
  have hy := h.norm_outerC_sub_le hK hS hR hs' ht
  have hv := norm_v_sub_le (be s) (be t)
  have hys : ‖vtxP K (be s) - outerC θ K s‖ ≤ 2 * R / sin θ + R := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_outerC_le hsn hK.isCompact hK.nonempty hR s,
      hR _ (vtxP_mem hK.isCompact hK.nonempty (be s))]
  have key : armGp θ K t - armGp θ K s =
      ⟪vtxP K (be t) - vtxP K (be s), v (be t)⟫ +
      ⟪vtxP K (be s) - outerC θ K s, v (be t) - v (be s)⟫ -
      ⟪outerC θ K t - outerC θ K s, v (be t)⟫ := by
    simp only [armGp, inner_sub_left, inner_sub_right]; ring
  rw [key]
  have e1 := abs_inner_v_le (vtxP K (be t) - vtxP K (be s)) (be t)
  have e2 := abs_real_inner_le_norm (vtxP K (be s) - outerC θ K s) (v (be t) - v (be s))
  have e3 := abs_inner_v_le (outerC θ K t - outerC θ K s) (be t)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hy
  rw [show be t - be s = t - s by simp only [be]; ring,
    abs_of_nonneg (sub_nonneg.2 hst)] at hv
  have e2' : ‖vtxP K (be s) - outerC θ K s‖ * ‖v (be t) - v (be s)‖ ≤
      (2 * R / sin θ + R) * (t - s) :=
    mul_le_mul hys hv (norm_nonneg _) (by positivity)
  refine (abs_add_sub_le _ _ _).trans ?_
  nlinarith

/-- **Lemma 7.1.4** (inequality form): `f' ≥ c f/s + m_θ(g)` at every interior point where `f` is
differentiable (proof of Proposition 7.3.2). -/
theorem deriv_f_ge (hS : Setup θ ω) {t : ℝ} (ht : t ∈ Ioo 0 ω)
    (hd : DifferentiableAt ℝ (armFm θ K) t) :
    cos θ / sin θ * armFm θ K t + mθ θ (armGp θ K t) ≤ deriv (armFm θ K) t := by
  have hsn := hS.sin_pos
  have hIcc : Icc 0 ω ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hy := (h.hasDerivWithinAt_outerC hK hS (Ioo_subset_Icc_self ht)).hasDerivAt hIcc
  have hva : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
    (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)
  have hΦ := (hy.sub_const (vtxM K (al θ t))).inner ℝ hva
  have hD := hΦ.sub hd.hasDerivAt
  have hval : ⟪outerC θ K t - vtxM K (al θ t), -u (al θ t)⟫ +
      ⟪(sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t)), v (al θ t)⟫ =
      (armGp θ K t + cos θ * armFm θ K t) / sin θ := by
    simp only [inner_neg_right, inner_sub_left, inner_outerC_u_al hsn.ne', inner_vtxM_u,
      inner_smul_left, inner_add_left, inner_v_v, inner_v_be_v_al, RCLike.conj_to_real]
    field_simp; ring
  rw [hval] at hD
  have hDτ : ∀ τ, ⟪outerC θ K τ - vtxM K (al θ t), v (al θ τ)⟫ - armFm θ K τ =
      ⟪vtxM K (al θ τ) - vtxM K (al θ t), v (al θ τ)⟫ := by
    intro τ; simp only [armFm, inner_sub_left]; ring
  obtain ⟨C, hC⟩ := h.lipschitzOnWith_armGp hK hS
  have hgc : ContinuousAt (armGp θ K) t := hC.continuousOn.continuousAt hIcc
  have key : (armGp θ K t + cos θ * armFm θ K t) / sin θ - deriv (armFm θ K) t ≤
      kθ θ (armGp θ K t) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ := exists_kθ_lt (θ := θ) hgc hε
    refine le_of_hasDerivAt_right hD
      (by simp only [Pi.sub_apply, hDτ, sub_self, inner_zero_left]) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : t < t + δ) ht.2)] with τ hτ
    rw [Pi.sub_apply, hDτ]
    have hτ1 : τ < t + δ := hτ.2.trans_le (min_le_left _ _)
    have hτ2 : τ < ω := hτ.2.trans_le (min_le_right _ _)
    refine (le_abs_self _).trans ((abs_inner_v_le _ _).trans ?_)
    refine h.norm_vtxM_al_sub_le hK ht.1.le hτ.1.le hτ2.le
      (by linarith [kθ_nonneg θ (armGp θ K t)]) fun σ hσ => (hδ' σ ?_).le
    rw [abs_of_nonneg (by linarith [hσ.1])]; linarith [hσ.2]
  simp only [mθ]
  have : cos θ / sin θ * armFm θ K t + armGp θ K t / sin θ =
      (armGp θ K t + cos θ * armFm θ K t) / sin θ := by ring
  linarith

/-- **Lemma 7.1.4** (mirror, inequality form): `−g' ≥ c g/s + m_θ(f)` at every interior point
where `g` is differentiable (proof of Proposition 7.3.2). -/
theorem deriv_g_ge (hS : Setup θ ω) {t : ℝ} (ht : t ∈ Ioo 0 ω)
    (hd : DifferentiableAt ℝ (armGp θ K) t) :
    cos θ / sin θ * armGp θ K t + mθ θ (armFm θ K t) ≤ -deriv (armGp θ K) t := by
  have hsn := hS.sin_pos
  have hIcc : Icc 0 ω ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hy := (h.hasDerivWithinAt_outerC hK hS (Ioo_subset_Icc_self ht)).hasDerivAt hIcc
  have hvb : HasDerivAt (fun s => v (be s)) (-u (be t)) t :=
    (hasDerivAt_v (be t)).comp_add_const t (π / 2)
  have hΦ := (hy.const_sub (vtxP K (be t))).inner ℝ hvb
  have hD := hd.hasDerivAt.sub hΦ
  have hval : ⟪vtxP K (be t) - outerC θ K t, -u (be t)⟫ +
      ⟪-((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t))), v (be t)⟫ =
      -((cos θ * armGp θ K t + armFm θ K t) / sin θ) := by
    simp only [inner_neg_right, inner_neg_left, inner_sub_left, inner_outerC_u_be hsn.ne',
      inner_vtxP_u, inner_smul_left, inner_add_left, inner_v_v, inner_v_al_v_be,
      RCLike.conj_to_real]
    field_simp; ring
  rw [hval] at hD
  have hDτ : ∀ τ, armGp θ K τ - ⟪vtxP K (be t) - outerC θ K τ, v (be τ)⟫ =
      -⟪vtxP K (be t) - vtxP K (be τ), v (be τ)⟫ := by
    intro τ; simp only [armGp, inner_sub_left]; ring
  obtain ⟨C, hC⟩ := h.lipschitzOnWith_armFm hK hS
  have hfc : ContinuousAt (armFm θ K) t := hC.continuousOn.continuousAt hIcc
  have key : deriv (armGp θ K) t - -((cos θ * armGp θ K t + armFm θ K t) / sin θ) ≤
      kθ θ (armFm θ K t) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ := exists_kθ_lt (θ := θ) hfc hε
    refine le_of_hasDerivAt_left hD
      (by simp only [Pi.sub_apply, hDτ, sub_self, inner_zero_left, neg_zero]) ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt (by linarith : t - δ < t) ht.1)] with τ hτ
    rw [Pi.sub_apply, hDτ]
    have hτ1 : t - δ < τ := (le_max_left _ _).trans_lt hτ.1
    have hτ2 : 0 < τ := (le_max_right _ _).trans_lt hτ.1
    have hb := h.norm_vtxP_be_sub_le hK hτ2.le hτ.2.le ht.2.le
      (M := kθ θ (armFm θ K t) + ε) (by linarith [kθ_nonneg θ (armFm θ K t)])
      fun σ hσ => (hδ' σ (by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hσ.2])]; linarith [hσ.1])).le
    have := abs_inner_v_le (vtxP K (be t) - vtxP K (be τ)) (be τ)
    rw [abs_le] at this
    nlinarith
  simp only [mθ]
  have : cos θ / sin θ * armGp θ K t + armFm θ K t / sin θ =
      (cos θ * armGp θ K t + armFm θ K t) / sin θ := by ring
  linarith

/-- **Proposition 7.3.2** (consequences of the density bounds): the side bounds on `σ_K` imply
all the conclusions of `DensityBounds` (no atoms, Lemma 7.1.1, Lemma 7.1.4, absolute
continuity and the end values `f(0) = g(ω) = 1/s`). -/
theorem densityBounds (hS : Setup θ ω) : DensityBounds θ ω K := by
  obtain ⟨Cf, hCf⟩ := h.lipschitzOnWith_armFm hK hS
  obtain ⟨Cg, hCg⟩ := h.lipschitzOnWith_armGp hK hS
  have hu : uIcc 0 ω = Icc 0 ω := uIcc_of_le hS.ω_pos.le
  refine
    { isCap := hK
      sigma_al_le := h.sigma_al_le
      sigma_be_le := h.sigma_be_le
      absCont_f := (hu ▸ hCf).absolutelyContinuousOnInterval
      absCont_g := (hu ▸ hCg).absolutelyContinuousOnInterval
      f_zero := hK.armFm_zero hS
      g_end := hK.armGp_end hS
      deriv_f := ?_
      deriv_g := ?_
      hasDerivWithinAt_outerC := fun t ht => h.hasDerivWithinAt_outerC hK hS ht }
  · filter_upwards [ae_differentiableAt_of_lipschitzOnWith hCf] with t ht hmem
    exact h.deriv_f_ge hK hS hmem (ht hmem)
  · filter_upwards [ae_differentiableAt_of_lipschitzOnWith hCg] with t ht hmem
    exact h.deriv_g_ge hK hS hmem (ht hmem)

end SigmaBounds

/-- **Proposition 7.3.2**, reduced to its measure-theoretic core `Prop732Sigma` (the limit side
bounds of Lemma 7.3.1 and Proposition 7.2.3). -/
theorem prop732_of (h : Prop732Sigma) : Prop732 :=
  fun θ ω K hS hL => (h θ ω K hS hL).densityBounds hL.isCap hS

end AngledSofa.Acute
