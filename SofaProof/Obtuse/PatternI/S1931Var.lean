import SofaProof.Obtuse.PatternI.S1931Fam

/-!
# Proposition 9.6.5 and Corollary 9.6.6 for obtuse `θ` (used in Lemma 19.3.4)

For `π/2 < θ < π`, `0 < φ < θ/2` and the triples `L_θ = L_θ(φ, θ − φ)` of Definition 19.2.1:

* `sigmaK_gapR_eq_zero`, `sigmaK_gapL_eq_zero`, `setIntegral_capI_eq`: for a grounded cap,
  `σ_K` vanishes on the gaps `(−π/2, α(0))` and `(β(θ), 3π/2)` (the lower corners lie in `K`,
  `S1961Gap.lean`), so the cap integral of the first variation lives on `J` and the floor.
* `Qmix_sub_two_mul_QθI`: **Proposition 9.6.5** for obtuse `θ`: at a triple with `Y_B = q(φ)`
  and `Y_D = q(θ − φ)`, the linear coefficient `M − 2Q_θ` of `Q_θ` along a Minkowski segment
  is the first variation `firstVarθ`. The proof is the one of `Conc96.Qmix_sub_two_mul_Qθ`,
  with the obtuse gap lemmas in place of the acute corner lemmas.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Acute.Conc96
open scoped RealInnerProductSpace Interval

variable {θ φ : ℝ} {K B D K' B' D' : Set ℝ²}

/-! ## Where `σ_K` lives for an obtuse cap -/

section Gaps

variable (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
include hθ1 hθ2 hK hg

/-- `σ_K((−π/2, α(0))) = 0` for a grounded cap. -/
theorem sigmaK_gapR_eq_zero : sigmaK K (Ioo (-(π / 2)) (al θ 0)) = 0 := by
  have hpi := pi_pos
  obtain ⟨p, hp, hpa, hp1⟩ := capI_cornerR hθ1 hθ2 hK hg
  refine sigmaK_Ioo_eq_zero_of_wedge hK.isCompact hK.nonempty hp ?_ ?_ ?_ hpa
  · simp only [al]; linarith
  · simp only [al]; linarith
  · have h2 := supportFn_add_two_pi K (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, capI_supp_floor hK hg] at h2
    rw [← h2, inner_eq, u_coord_zero, u_coord_one, cos_neg, sin_neg, cos_pi_div_two,
      sin_pi_div_two, hp1]
    ring

/-- `σ_K((β(θ), 3π/2)) = 0` for a grounded cap. -/
theorem sigmaK_gapL_eq_zero : sigmaK K (Ioo (be θ) (3 * π / 2)) = 0 := by
  have hpi := pi_pos
  obtain ⟨p, hp, hpa, hp1⟩ := capI_cornerL hθ1 hθ2 hK hg
  refine sigmaK_Ioo_eq_zero_of_wedge hK.isCompact hK.nonempty hp ?_ ?_ hpa ?_
  · simp only [be]; linarith
  · simp only [be]; linarith
  · rw [capI_supp_floor hK hg, inner_u_three_pi_div_two, hp1, neg_zero]

/-- **The cap contributes only on `J` and the floor** (proof of Proposition 9.6.5). -/
theorem setIntegral_capI_eq {f : ℝ → ℝ} (hf0 : f (3 * π / 2) = 0) :
    ∫ ψ in Ioc (-(π / 2)) (3 * π / 2), f ψ ∂(sigmaK K) =
      ∫ ψ in Icc (al θ 0) (be θ), f ψ ∂(sigmaK K) := by
  have hpi := pi_pos
  have hal : -(π / 2) < al θ 0 := by simp only [al]; linarith
  have hbe : be θ < 3 * π / 2 := by simp only [be]; linarith
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
    (fun x hx => ⟨hal.trans_le hx.1, hx.2.trans hbe.le⟩) ?_
  have hN : sigmaK K (Ioo (-(π / 2)) (al θ 0) ∪ Ioo (be θ) (3 * π / 2)) = 0 :=
    measure_union_null (sigmaK_gapR_eq_zero hθ1 hθ2 hK hg) (sigmaK_gapL_eq_zero hθ1 hθ2 hK hg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hxN hx
  obtain ⟨⟨hx1, hx2⟩, hxJ⟩ := hx
  rcases hx2.lt_or_eq with hx2 | hx2
  · exfalso
    rcases lt_or_ge x (al θ 0) with h1 | h1
    · exact hxN (Or.inl ⟨hx1, h1⟩)
    · rcases le_or_gt x (be θ) with h2 | h2
      · exact hxJ ⟨h1, h2⟩
      · exact hxN (Or.inr ⟨h2, hx2⟩)
  · rw [hx2, hf0]

end Gaps

/-! ## Proposition 9.6.5 for obtuse `θ` -/

/-- **Proposition 9.6.5** for `π/2 < θ < π`: at a triple of `L_θ` with `Y_B = q(φ)` and
`Y_D = q(θ − φ)`, the linear coefficient of `λ ↦ Q_θ(P_λ)` toward `P*` is `firstVarθ`. -/
theorem Qmix_sub_two_mul_QθI (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriplesI θ φ (θ - φ) K B D) (hXB : vtxP B (al θ φ + π) = innerC θ K φ)
    (hYD : vtxM D (be (θ - φ) + π) = innerC θ K (θ - φ))
    (hP' : InTriplesI θ φ (θ - φ) K' B' D') :
    Qmix θ φ K B D K' B' D' - 2 * QθI θ φ (θ - φ) K B D = firstVarθ θ φ K B D K' B' D' := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθ2
    rw [cos_pi] at this; linarith
  have hKcap := hP.cap
  have hK'cap := hP'.cap
  have hKc := hKcap.isCompact
  have hKne := hKcap.nonempty
  have hK'c := hK'cap.isCompact
  have hK'ne := hK'cap.nonempty
  have hBc := hP.body_B.isCompact
  have hBne := hP.body_B.nonempty
  have hB'c := hP'.body_B.isCompact
  have hB'ne := hP'.body_B.nonempty
  have hDc := hP.body_D.isCompact
  have hDne := hP.body_D.nonempty
  have hD'c := hP'.body_D.isCompact
  have hD'ne := hP'.body_D.nonempty
  -- the cap
  have c1 := volB_sub_two_mul_volumeReal hKc hKcap.convex hKne hK'c hK'ne
  rw [setIntegral_capI_eq hθ1 hθ2 hKcap hP.grounded
    (f := fun ψ => supportFn K' ψ - supportFn K ψ)
    (by simp only [capI_supp_floor hKcap hP.grounded, capI_supp_floor hK'cap hP'.grounded,
      sub_zero])] at c1
  simp only [measureReal_def] at c1
  -- the tail `D`
  have hDab : 3 * π / 2 < be (θ - φ) + π := by simp only [be]; linarith
  have c2 := convB_add_convB_sub hDc hDne hD'c hD'ne hDab
  have z2 : Sofa.segJ (vtxP D (3 * π / 2)) (vtxP D' (3 * π / 2)) = 0 :=
    segJ_eq_zero_of_line_zero (by rw [inner_vtxP_u, triplesI_D_floor hP])
      (by rw [inner_vtxP_u, triplesI_D_floor hP'])
  have iD : ∫ ψ in Ioo (3 * π / 2) (be (θ - φ) + π), (supportFn D' ψ - supportFn D ψ)
      ∂(sigmaK D) = ∫ t, (supportFn D' (be t + π) - supportFn D (be t + π)) ∂(brSigD θ φ D) := by
    rw [BalCrit.brSigD_eq, BalCrit.integral_map_sub_restrict]
    have e : ∀ ψ : ℝ, be (ψ - (π + π / 2)) + π = ψ := fun ψ => by simp only [be]; ring
    simp only [e]
    congr 2; simp only [be]; ring_nf
  -- the tail `B`
  have hBab : al θ φ + π < 3 * π / 2 := by simp only [al]; linarith
  have c6 := convB_add_convB_sub hBc hBne hB'c hB'ne hBab
  have z6 : Sofa.segJ (vtxM B (3 * π / 2)) (vtxM B' (3 * π / 2)) = 0 :=
    segJ_eq_zero_of_line_zero (by rw [inner_vtxM_u, triplesI_B_floor hP])
      (by rw [inner_vtxM_u, triplesI_B_floor hP'])
  have iB : ∫ ψ in Ioo (al θ φ + π) (3 * π / 2), (supportFn B' ψ - supportFn B ψ)
      ∂(sigmaK B) = ∫ t, (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ∂(brSigB θ φ B) := by
    rw [BalCrit.brSigB_eq, BalCrit.integral_map_sub_restrict]
    have e : ∀ ψ : ℝ, al θ (ψ - (π + (π / 2 - θ))) + π = ψ := fun ψ => by simp only [al]; ring
    simp only [e]
    congr 2; simp only [al]; ring_nf
  -- the core
  have hpq : φ ≤ θ - φ := by linarith
  have c4 := cornB_sub_two_mul_curveJ hs hKc hKne hK'c hK'ne hpq
  have iC : ∫ t in φ..(θ - φ), Acute.cross (innerC θ K' t - innerC θ K t) (innerD θ K t) =
      ∫ t in φ..(θ - φ), (capArmG θ K t * (supportFn K' (al θ t) - supportFn K (al θ t)) +
        capArmF θ K t * (supportFn K' (be t) - supportFn K (be t))) :=
    intervalIntegral.integral_congr fun t _ => cross_sub_innerD hs hc t
  rw [iC] at c4
  rw [iD, sofa_segJ_eq, sofa_segJ_eq] at c2
  rw [iB, sofa_segJ_eq, sofa_segJ_eq] at c6
  rw [sofa_segJ_eq] at z2 z6
  rw [hYD] at c2
  rw [hXB] at c6
  have f1 := segJ_self' (innerC θ K (θ - φ))
  have f2 := segJ_self' (innerC θ K φ)
  have f3 := segJ_comm' (vtxM D' (be (θ - φ) + π)) (innerC θ K (θ - φ))
  have f4 := segJ_comm' (innerC θ K' φ) (innerC θ K φ)
  unfold Qmix QθI firstVarθ
  simp only [arcJ_eq_convJ, hXB, hYD]
  linarith

/-! ## The arms of Corollary 9.6.6 and of (19.4) -/

theorem tan_half_eq_div (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) :
    tan (θ / 2) = sin θ / (1 + cos θ) := by
  have hτ := tan_half_mul_one_add_cos hs.ne'
  field_simp; linarith

theorem inner_wθ_v_al (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (t : ℝ) :
    ⟪wθ θ t, v (al θ t)⟫ = tan (θ / 2) := by
  have h1 : ⟪u (al θ t), v (al θ t)⟫ = 0 := by rw [real_inner_comm, inner_v_u', sub_self, sin_zero]
  have h2 : ⟪u (be t), v (al θ t)⟫ = sin θ := by
    rw [real_inner_comm, inner_v_u']; congr 1; simp only [al, be]; ring
  rw [wθ, real_inner_smul_left, inner_add_left, h1, h2, tan_half_eq_div hs hc]
  field_simp; ring

theorem inner_wθ_v_be (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (t : ℝ) :
    ⟪wθ θ t, v (be t)⟫ = -tan (θ / 2) := by
  have h1 : ⟪u (be t), v (be t)⟫ = 0 := by rw [real_inner_comm, inner_v_u', sub_self, sin_zero]
  have h2 : ⟪u (al θ t), v (be t)⟫ = -sin θ := by
    rw [real_inner_comm, inner_v_u', ← sin_neg]; congr 1; simp only [al, be]; ring
  rw [wθ, real_inner_smul_left, inner_add_left, h1, h2, tan_half_eq_div hs hc]
  field_simp; ring

/-- `G` of (19.4) is the arm `G = (g⁺ − τ)/s` of Corollary 9.6.6. -/
theorem armG_eq_capArmG (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (K : Set ℝ²) (t : ℝ) :
    armG θ K t = capArmG θ K t := by
  rw [armG, capArmG, Acute.armGp_eq, innerC, inner_sub_left, inner_wθ_v_be hs hc]
  ring

/-- `F` of (19.4) is the arm `F = (f⁺ − τ)/s` of Corollary 9.6.6 where `σ_K` has no atom at
`α(t)`. -/
theorem armF_eq_capArmF (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) {K : Set ℝ²} {t : ℝ}
    (hl : edgeLength K (al θ t) = 0) : armF θ K t = capArmF θ K t := by
  rw [armF, capArmF, Acute.armFp_eq, innerC, inner_sub_left, inner_wθ_v_al hs hc]
  have : edgeMax K (al θ t) = edgeMin K (al θ t) := by
    have := hl; unfold edgeLength at this; linarith
  rw [this]; ring

/-! ## Measure-theoretic helpers -/

/-- A change of variables for set integrals over intervals. -/
theorem setIntegral_Ioo_shift (F : ℝ → ℝ) (a b c : ℝ) :
    ∫ ψ in Ioo a b, F ψ = ∫ t in Icc (a - c) (b - c), F (t + c) := by
  rw [integral_Icc_eq_integral_Ioo, ← preimage_add_const_Ioo,
    (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (measurableEmbedding_addRight c) F (Ioo a b)]

/-- On an interval where `μ ≪ λ`, integrals against `μ` are integrals against its density. -/
theorem setIntegral_eq_rnDeriv (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) (hac : μ.restrict s ≪ volume) (g : ℝ → ℝ) :
    ∫ ψ in s, g ψ ∂μ = ∫ ψ in s, g ψ * (μ.rnDeriv volume ψ).toReal := by
  have h1 : μ.restrict s = (volume.restrict s).withDensity (μ.rnDeriv volume) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    rw [withDensity_congr_ae (Measure.rnDeriv_restrict μ volume hs), withDensity_indicator hs]
  rw [h1, integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))]
  congr 1; funext ψ; rw [smul_eq_mul, mul_comm]

theorem measurable_rhoAl (θ : ℝ) (K : Set ℝ²) : Measurable (rhoAl θ K) :=
  ((Measure.measurable_rnDeriv _ _).comp (measurable_id.add_const _)).ennreal_toReal

theorem measurable_rhoBe (K : Set ℝ²) : Measurable (rhoBe K) :=
  ((Measure.measurable_rnDeriv _ _).comp (measurable_id.add_const _)).ennreal_toReal

theorem isFiniteMeasure_Icc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Icc a b)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- The split of a density along a balance identity `ρ = G 𝟙_I + (1 − ρ) 𝟙_{[T, U]}`. -/
theorem integral_split_dens {ρ G g : ℝ → ℝ} (hρ : Measurable ρ) (hG : Measurable G)
    (hg : Measurable g) {C M : ℝ} (hGC : ∀ t, |G t| ≤ C) (hgM : ∀ t, |g t| ≤ M)
    {a b φ χ T U : ℝ} (hI : Icc φ χ ⊆ Icc a b) (hT : Icc T U ⊆ Icc a b)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ρ t = (if t ∈ Icc φ χ then G t else 0) + (if t ∈ Icc T U then 1 - ρ t else 0)) :
    (∫ t in Icc a b, g t * ρ t) =
      (∫ t in Icc φ χ, G t * g t) + ∫ t in Icc T U, (1 - ρ t) * g t := by
  have := isFiniteMeasure_Icc a b
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hGC 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  have hb : ∀ᵐ t ∂(volume.restrict (Icc a b)), |ρ t| ≤ C + 1 := by
    filter_upwards [hd] with t ht
    have hG := abs_le.1 (hGC t)
    rw [abs_le]
    split_ifs at ht <;> constructor <;> linarith
  have i1 : Integrable (fun t => (Icc φ χ).indicator (fun t => G t * g t) t)
      (volume.restrict (Icc a b)) := by
    refine (BalCrit.integrable_of_abs_le (hG.mul hg) (C * M) fun t => ?_).indicator
      measurableSet_Icc
    show |G t * g t| ≤ C * M
    rw [abs_mul]; exact mul_le_mul (hGC t) (hgM t) (abs_nonneg _) hC0
  have i2 : Integrable (fun t => (Icc T U).indicator (fun t => (1 - ρ t) * g t) t)
      (volume.restrict (Icc a b)) := by
    refine (Integrable.of_bound ((measurable_const.sub hρ).mul hg).aestronglyMeasurable
      ((C + 2) * M) ?_).indicator measurableSet_Icc
    filter_upwards [hb] with t ht
    show |(1 - ρ t) * g t| ≤ (C + 2) * M
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans ?_) (hgM t) (abs_nonneg _) (by linarith)
    rw [abs_one]; linarith
  have e : (∫ t in Icc a b, g t * ρ t) = ∫ t in Icc a b,
      ((Icc φ χ).indicator (fun t => G t * g t) t +
        (Icc T U).indicator (fun t => (1 - ρ t) * g t) t) := by
    refine integral_congr_ae ?_
    filter_upwards [hd] with t ht
    simp only [indicator_apply]
    split_ifs at ht ⊢ <;> linear_combination g t * ht
  rw [e, integral_add i1 i2, setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator measurableSet_Icc, inter_eq_right.2 hI, inter_eq_right.2 hT]

/-- The tail integral against a measure with density `(1 − ρ)⁺` on `[T, U]`, where `ρ ≤ 1`. -/
theorem integral_tail_dens {ν : Measure ℝ} {ρ : ℝ → ℝ} (hρ : Measurable ρ) {T U : ℝ}
    (hν : ν = (volume.restrict (Icc T U)).withDensity (fun t => ENNReal.ofReal (1 - ρ t)))
    (hle : ∀ᵐ t ∂(volume.restrict (Icc T U)), ρ t ≤ 1) (g : ℝ → ℝ) :
    ∫ t, g t ∂ν = ∫ t in Icc T U, (1 - ρ t) * g t := by
  have hm : Measurable (fun t => ENNReal.ofReal (1 - ρ t)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
  rw [hν, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hle] with t ht
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by linarith)]

/-! ## Corollary 9.6.6 for obtuse `θ` -/

/-- For a regular cap, `σ_K` has no atom at `ψ ∈ J ∖ {π/2}`. -/
theorem sigmaK_singleton_eq_zero (hreg : IsRegularCapI θ K) {ψ : ℝ} (hψ : ψ ∈ Jθ θ \ {π / 2}) :
    sigmaK K {ψ} = 0 := by
  have h1 : (sigmaK K).restrict (Jθ θ \ {π / 2}) {ψ} = 0 := hreg.ac Real.volume_singleton
  rwa [Measure.restrict_apply (measurableSet_singleton ψ), singleton_inter_of_mem hψ] at h1

/-- For a regular cap, the edges with normals in `J ∖ {π/2}` are points. -/
theorem edgeLength_eq_zero_of_reg (hreg : IsRegularCapI θ K) {ψ : ℝ}
    (hψ : ψ ∈ Jθ θ \ {π / 2}) : edgeLength K ψ = 0 := by
  have h := sigmaK_singleton_eq_zero hreg hψ
  rw [sigmaK_singleton hreg.isCap.isCompact hreg.isCap.nonempty, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm h (edgeLength_nonneg hreg.isCap.isCompact hreg.isCap.nonempty ψ)

/-- On the open arcs of `J`, `σ_K` of a regular cap is absolutely continuous. -/
theorem restrict_ac_of_subset (hreg : IsRegularCapI θ K) {s : Set ℝ}
    (hs : s ⊆ Jθ θ \ {π / 2}) : (sigmaK K).restrict s ≪ volume := by
  refine (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hs le_rfl)).trans hreg.ac

/-- The cap part of the first variation of a regular cap, in terms of the densities:
`∫_J δh dσ_K = ∫_0^θ δa ρ_α dt + ∫_0^θ δb ρ_β dt` when `δh(π/2) = 0`. -/
theorem setIntegral_J_eq_rho (hθ0 : 0 < θ) (hreg : IsRegularCapI θ K) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hgC : ∀ ψ, |g ψ| ≤ C) (htop : g (π / 2) = 0) :
    ∫ ψ in Icc (al θ 0) (be θ), g ψ ∂(sigmaK K) =
      (∫ t in Icc 0 θ, g (al θ t) * rhoAl θ K t) + ∫ t in Icc 0 θ, g (be t) * rhoBe K t := by
  have hKc := hreg.isCap.isCompact
  have hKne := hreg.isCap.nonempty
  have hfinK : ∀ a b : ℝ, IsFiniteMeasure ((sigmaK K).restrict (Ioo a b)) := fun a b =>
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hKc hKne a b)
      (measure_mono Ioo_subset_Ioc_self))
  have hJ0 : al θ 0 ∈ Jθ θ \ {π / 2} :=
    ⟨⟨by simp only [al]; linarith, by simp only [al]; linarith⟩,
      by simp only [mem_singleton_iff, al]; intro h; linarith⟩
  have hJθ : be θ ∈ Jθ θ \ {π / 2} :=
    ⟨⟨by simp only [be]; linarith, by simp only [be]; linarith⟩,
      by simp only [mem_singleton_iff, be]; intro h; linarith⟩
  have hn0 := sigmaK_singleton_eq_zero hreg hJ0
  have hn1 := sigmaK_singleton_eq_zero hreg hJθ
  -- split `J` at the top
  have hsplit : ∫ ψ in Icc (al θ 0) (be θ), g ψ ∂(sigmaK K) =
      (∫ ψ in Ioo (π / 2 - θ) (π / 2), g ψ ∂(sigmaK K)) +
        ∫ ψ in Ioo (π / 2) (θ + π / 2), g ψ ∂(sigmaK K) := by
    have hae : Icc (al θ 0) (be θ) =ᵐ[sigmaK K] Ioo (al θ 0) (be θ) :=
      (Ioo_ae_eq_Icc' hn0 hn1).symm
    rw [setIntegral_congr_set hae, al_zero, show be θ = θ + π / 2 from rfl]
    have h1 : π / 2 - θ < π / 2 := by linarith
    have h2 : π / 2 < θ + π / 2 := by linarith
    have hint : ∀ a b : ℝ, IntegrableOn g (Ioo a b) (sigmaK K) := fun a b => by
      have := hfinK a b
      exact BalCrit.integrable_of_abs_le hg _ hgC
    have hint1 : IntegrableOn g {π / 2} (sigmaK K) := by
      have : IsFiniteMeasure ((sigmaK K).restrict {π / 2}) :=
        isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
          (sigmaK_Ioc_ne_top hKc hKne (π / 2 - 1) (π / 2))
          (measure_mono (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)))
      exact BalCrit.integrable_of_abs_le hg _ hgC
    have hIco : IntegrableOn g (Ico (π / 2) (θ + π / 2)) (sigmaK K) := by
      rw [← Ioo_insert_left h2, insert_eq]; exact hint1.union (hint _ _)
    have hd1 : Disjoint (Ioo (π / 2 - θ) (π / 2)) (Ico (π / 2) (θ + π / 2)) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, hx⟩ hx'
      linarith [hx'.1]
    have hd2 : Disjoint ({π / 2} : Set ℝ) (Ioo (π / 2) (θ + π / 2)) := by
      rw [disjoint_singleton_left]; exact fun h => lt_irrefl _ h.1
    rw [← Ioo_union_Ico_eq_Ioo h1 h2.le, setIntegral_union hd1 measurableSet_Ico (hint _ _) hIco,
      ← Ioo_insert_left h2, insert_eq, setIntegral_union hd2 measurableSet_Ioo hint1 (hint _ _),
      integral_singleton, htop, smul_zero, zero_add]
  rw [hsplit]
  have sα : Ioo (π / 2 - θ) (π / 2) ⊆ Jθ θ \ {π / 2} := fun x hx =>
    ⟨⟨hx.1.le, by linarith [hx.2]⟩, fun h => (ne_of_lt hx.2) h⟩
  have sβ : Ioo (π / 2) (θ + π / 2) ⊆ Jθ θ \ {π / 2} := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun h => (ne_of_gt hx.1) h⟩
  rw [setIntegral_eq_rnDeriv _ measurableSet_Ioo (restrict_ac_of_subset hreg sα),
    setIntegral_eq_rnDeriv _ measurableSet_Ioo (restrict_ac_of_subset hreg sβ),
    setIntegral_Ioo_shift _ _ _ (π / 2 - θ), setIntegral_Ioo_shift _ _ _ (π / 2)]
  rw [show π / 2 - θ - (π / 2 - θ) = 0 by ring, show π / 2 - (π / 2 - θ) = θ by ring,
    show π / 2 - π / 2 = (0 : ℝ) by ring, show θ + π / 2 - π / 2 = θ by ring]
  rfl

/-- **Corollary 9.6.6** for `π/2 < θ < π`, at a regular cap whose densities satisfy the balance
`ρ_α = G 𝟙_I + (1 − ρ_α) 𝟙_{[T, θ]}`, `ρ_β = F 𝟙_I + (1 − ρ_β) 𝟙_{[0, S]}` (with `ρ ≤ 1` on the
tails), and whose tail bodies have length measures `σ̆_B = (1 − ρ_α) 𝟙_{[T, θ]} dt`,
`σ̆_D = (1 − ρ_β) 𝟙_{[0, S]} dt`, supported where the wall constraints are tight: the first
variation toward any triple of `L_θ` is nonpositive. -/
theorem firstVarθ_nonpos_of_tails (hθ2 : θ < π) (hφ0 : 0 < φ)
    (hφθ : φ < θ / 2) (hP : InTriplesI θ φ (θ - φ) K B D) (hreg : IsRegularCapI θ K)
    (hP' : InTriplesI θ φ (θ - φ) K' B' D') {T S : ℝ} (hT : φ ≤ T) (hS : S ≤ θ - φ)
    (dal : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoAl θ K t =
      (if t ∈ Icc φ (θ - φ) then armG θ K t else 0) + (if t ∈ Icc T θ then 1 - rhoAl θ K t else 0))
    (dbe : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoBe K t =
      (if t ∈ Icc φ (θ - φ) then armF θ K t else 0) + (if t ∈ Icc 0 S then 1 - rhoBe K t else 0))
    (lal : ∀ᵐ t ∂(volume.restrict (Icc T θ)), rhoAl θ K t ≤ 1)
    (lbe : ∀ᵐ t ∂(volume.restrict (Icc 0 S)), rhoBe K t ≤ 1)
    (sB : brSigB θ φ B =
      (volume.restrict (Icc T θ)).withDensity (fun t => ENNReal.ofReal (1 - rhoAl θ K t)))
    (sD : brSigD θ φ D =
      (volume.restrict (Icc 0 S)).withDensity (fun t => ENNReal.ofReal (1 - rhoBe K t)))
    (cB : ∀ t ∈ Icc T θ, supportFn K (al θ t) + supportFn B (al θ t + π) = 1)
    (cD : ∀ t ∈ Icc 0 S, supportFn K (be t) + supportFn D (be t + π) = 1) :
    firstVarθ θ φ K B D K' B' D' ≤ 0 := by
  have hpi := pi_pos
  have hθ0 : 0 < θ := by linarith
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ2
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθ2
    rw [cos_pi] at this; linarith
  have hK := hP.cap
  have hK' := hP'.cap
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  have hK'c := hK'.isCompact
  have hK'ne := hK'.nonempty
  obtain ⟨R, -, hR⟩ := exists_radius hKc hKne
  obtain ⟨R', -, hR'⟩ := exists_radius hK'c hK'ne
  have hRB : ∀ p ∈ B, ‖p‖ ≤ R := fun p hp => hR p (hP.B_sub hp)
  have hRD : ∀ p ∈ D, ‖p‖ ≤ R := fun p hp => hR p (hP.D_sub hp)
  have hRB' : ∀ p ∈ B', ‖p‖ ≤ R' := fun p hp => hR' p (hP'.B_sub hp)
  have hRD' : ∀ p ∈ D', ‖p‖ ≤ R' := fun p hp => hR' p (hP'.D_sub hp)
  have hBc := hP.body_B.isCompact
  have hBne := hP.body_B.nonempty
  have hDc := hP.body_D.isCompact
  have hDne := hP.body_D.nonempty
  have hB'c := hP'.body_B.isCompact
  have hB'ne := hP'.body_B.nonempty
  have hD'c := hP'.body_D.isCompact
  have hD'ne := hP'.body_D.nonempty
  set dh : ℝ → ℝ := fun ψ => supportFn K' ψ - supportFn K ψ with hdh
  set da : ℝ → ℝ := fun t => supportFn K' (al θ t) - supportFn K (al θ t) with hda
  set db : ℝ → ℝ := fun t => supportFn K' (be t) - supportFn K (be t) with hdb
  set dp : ℝ → ℝ := fun t => supportFn B' (al θ t + π) - supportFn B (al θ t + π) with hdp
  set dr : ℝ → ℝ := fun t => supportFn D' (be t + π) - supportFn D (be t + π) with hdr
  obtain ⟨mdh, bdh⟩ := BalCrit.dh_bounds hKc hKne hK'c hK'ne hR hR' id continuous_id
  obtain ⟨mda, bda⟩ := BalCrit.dh_bounds hKc hKne hK'c hK'ne hR hR' (al θ)
    (by unfold al; fun_prop)
  obtain ⟨mdb, bdb⟩ := BalCrit.dh_bounds hKc hKne hK'c hK'ne hR hR' be (by unfold be; fun_prop)
  obtain ⟨mdp, bdp⟩ := BalCrit.dh_bounds hBc hBne hB'c hB'ne hRB hRB' (fun t => al θ t + π)
    (by unfold al; fun_prop)
  obtain ⟨mdr, bdr⟩ := BalCrit.dh_bounds hDc hDne hD'c hD'ne hRD hRD' (fun t => be t + π)
    (by unfold be; fun_prop)
  have mG := BalCrit.measurable_capArmG hKc hKne θ
  have mF := BalCrit.measurable_capArmF hKc hKne θ
  have bG := BalCrit.abs_capArmG_le hsθ hKc hKne hR
  have bF := BalCrit.abs_capArmF_le hsθ hKc hKne hR
  have mρa := measurable_rhoAl θ K
  have mρb := measurable_rhoBe K
  -- the balance in terms of the arms of Corollary 9.6.6
  have dal' : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoAl θ K t =
      (if t ∈ Icc φ (θ - φ) then capArmG θ K t else 0) +
        (if t ∈ Icc T θ then 1 - rhoAl θ K t else 0) := by
    filter_upwards [dal] with t ht
    simpa only [armG_eq_capArmG hsθ hc] using ht
  have dbe' : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoBe K t =
      (if t ∈ Icc φ (θ - φ) then capArmF θ K t else 0) +
        (if t ∈ Icc 0 S then 1 - rhoBe K t else 0) := by
    filter_upwards [dbe] with t ht
    refine ht.trans ?_
    congr 1
    split_ifs with h
    · refine armF_eq_capArmF hsθ hc (edgeLength_eq_zero_of_reg hreg ⟨⟨?_, ?_⟩, ?_⟩)
      · simp only [al]; linarith [h.1]
      · simp only [al]; linarith [h.2]
      · simp only [mem_singleton_iff, al]; intro h'; linarith [h.2]
    · rfl
  have hI : Icc φ (θ - φ) ⊆ Icc 0 θ := Icc_subset_Icc (by linarith) (by linarith)
  have hTs : Icc T θ ⊆ Icc 0 θ := Icc_subset_Icc (by linarith) le_rfl
  have hSs : Icc 0 S ⊆ Icc 0 θ := Icc_subset_Icc le_rfl (by linarith)
  -- Step 1: the cap
  have htop : dh (π / 2) = 0 := by simp only [hdh, hK.supp_top, hK'.supp_top, sub_self]
  have mdh' : Measurable dh := mdh
  have bdh' : ∀ ψ, |dh ψ| ≤ R' + R := bdh
  have hcap := setIntegral_J_eq_rho hθ0 hreg mdh' bdh' htop
  have sα := integral_split_dens mρa mG mda bG bda hI hTs dal'
  have sβ := integral_split_dens mρb mF mdb bF bdb hI hSs dbe'
  -- Step 2: the tails
  have tB := integral_tail_dens mρa sB lal dp
  have tD := integral_tail_dens mρb sD lbe dr
  -- Step 3: the core
  have := isFiniteMeasure_Icc φ (θ - φ)
  have hcore : (∫ t in φ..(θ - φ), (capArmG θ K t * da t + capArmF θ K t * db t)) =
      (∫ t in Icc φ (θ - φ), capArmG θ K t * da t) +
        ∫ t in Icc φ (θ - φ), capArmF θ K t * db t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine integral_add ?_ ?_
    · exact BalCrit.integrable_of_abs_le (mG.mul mda) _ fun t => by
        rw [abs_mul]; exact mul_le_mul (bG t) (bda t) (abs_nonneg _) ((abs_nonneg _).trans (bG t))
    · exact BalCrit.integrable_of_abs_le (mF.mul mdb) _ fun t => by
        rw [abs_mul]; exact mul_le_mul (bF t) (bdb t) (abs_nonneg _) ((abs_nonneg _).trans (bF t))
  -- Step 4: the signs on the tails
  have nB : ∫ t in Icc T θ, (1 - rhoAl θ K t) * (da t + dp t) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [lal, ae_restrict_mem measurableSet_Icc] with t hl ht
    have hw := hP'.wallB t ⟨hT.trans ht.1, ht.2⟩
    have hc' := cB t ht
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    show supportFn K' (al θ t) - supportFn K (al θ t) +
      (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ≤ 0
    linarith
  have nD : ∫ t in Icc 0 S, (1 - rhoBe K t) * (db t + dr t) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [lbe, ae_restrict_mem measurableSet_Icc] with t hl ht
    have hw := hP'.wallD t ⟨ht.1, ht.2.trans hS⟩
    have hc' := cD t ht
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    show supportFn K' (be t) - supportFn K (be t) +
      (supportFn D' (be t + π) - supportFn D (be t + π)) ≤ 0
    linarith
  -- integrability on the tails
  have intT : ∀ {T' U' : ℝ} {ρ g : ℝ → ℝ}, Measurable ρ → Measurable g → (∀ t, |g t| ≤ R' + R) →
      (∀ᵐ t ∂(volume.restrict (Icc T' U')), |ρ t| ≤ (2 * R / sin θ + R + |tan (θ / 2)|) /
        sin θ + 1) →
      Integrable (fun t => (1 - ρ t) * g t) (volume.restrict (Icc T' U')) := by
    intro T' U' ρ g hρ hg hgb hρb
    have := isFiniteMeasure_Icc T' U'
    refine Integrable.of_bound ((measurable_const.sub hρ).mul hg).aestronglyMeasurable
      (((2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 2) * (R' + R)) ?_
    filter_upwards [hρb] with t ht
    show |(1 - ρ t) * g t| ≤ _
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans ?_) (hgb t) (abs_nonneg _) ?_
    · rw [abs_one]; linarith
    · have := abs_nonneg (ρ t); linarith
  have bρ : ∀ {ρ G : ℝ → ℝ} {p q r w : ℝ} (_ : ∀ t, |G t| ≤ (2 * R / sin θ + R + |tan (θ / 2)|) /
      sin θ), (∀ᵐ t ∂(volume.restrict (Icc 0 θ)), ρ t = (if t ∈ Icc p q then G t else 0) +
        (if t ∈ Icc r w then 1 - ρ t else 0)) →
      ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), |ρ t| ≤ (2 * R / sin θ + R + |tan (θ / 2)|) / sin θ + 1 := by
    intro ρ G p q r w hG hd
    have hC0 := (abs_nonneg _).trans (hG 0)
    filter_upwards [hd] with t ht
    have := abs_le.1 (hG t)
    rw [abs_le]
    split_ifs at ht <;> constructor <;> linarith
  have bα := ae_restrict_of_ae_restrict_of_subset hTs (bρ bG dal')
  have bβ := ae_restrict_of_ae_restrict_of_subset hSs (bρ bF dbe')
  have iα1 := intT mρa mda bda bα
  have iα2 := intT mρa mdp bdp bα
  have iβ1 := intT mρb mdb bdb bβ
  have iβ2 := intT mρb mdr bdr bβ
  have eB : ∫ t in Icc T θ, (1 - rhoAl θ K t) * (da t + dp t) =
      (∫ t in Icc T θ, (1 - rhoAl θ K t) * da t) + ∫ t in Icc T θ, (1 - rhoAl θ K t) * dp t := by
    rw [← integral_add iα1 iα2]; congr 1; funext t; ring
  have eD : ∫ t in Icc 0 S, (1 - rhoBe K t) * (db t + dr t) =
      (∫ t in Icc 0 S, (1 - rhoBe K t) * db t) + ∫ t in Icc 0 S, (1 - rhoBe K t) * dr t := by
    rw [← integral_add iβ1 iβ2]; congr 1; funext t; ring
  -- assemble
  have hfv : firstVarθ θ φ K B D K' B' D' =
      (∫ ψ in Icc (al θ 0) (be θ), dh ψ ∂(sigmaK K)) -
        (∫ t in φ..(θ - φ), (capArmG θ K t * da t + capArmF θ K t * db t)) +
        (∫ t, dp t ∂(brSigB θ φ B)) + ∫ t, dr t ∂(brSigD θ φ D) := rfl
  have hα' : (∫ t in Icc 0 θ, dh (al θ t) * rhoAl θ K t) = ∫ t in Icc 0 θ, da t * rhoAl θ K t :=
    rfl
  have hβ' : (∫ t in Icc 0 θ, dh (be t) * rhoBe K t) = ∫ t in Icc 0 θ, db t * rhoBe K t := rfl
  rw [hfv, hcap, hα', hβ', sα, sβ, hcore, tB, tD]
  linarith

/-! ## Lemma 19.3.4 -/

/-- The tail bodies of the reference triple, as used in the proof of **Lemma 19.3.4**, with
`T = θ − ψ`: the right tail has length measure `σ̆_B = (1 − ρ_α) 𝟙_{[T, θ]} dt` and touches
the outer wall along `[T, θ]` (`a + p = 1`), and the left tail has `σ̆_D = (1 − ρ_β) 𝟙_{[0, ψ]} dt`
and `b + r = 1` on `[0, ψ]`. ("By Lemma 19.3.3 the right tail joins the core at `q(φ)` and
follows `E_B` with velocity `(ρ_α − 1) v_α` on `[T, θ]`. The intervening normals all support the
same junction point. Thus its length measure is `(1 − ρ_α) 1_{[T, θ]} dt`, concentrated where
the corresponding wall constraint is tight.") -/
structure TailLength (θ ψ : ℝ) (B D : Set ℝ²) : Prop where
  sigB : brSigB θ (phiG θ) B =
    (volume.restrict (Icc (θ - ψ) θ)).withDensity (fun t => ENNReal.ofReal (1 - rhoAl θ (Kstar θ) t))
  sigD : brSigD θ (phiG θ) D =
    (volume.restrict (Icc 0 ψ)).withDensity (fun t => ENNReal.ofReal (1 - rhoBe (Kstar θ) t))
  contactB : ∀ t ∈ Icc (θ - ψ) θ, supportFn (Kstar θ) (al θ t) + supportFn B (al θ t + π) = 1
  contactD : ∀ t ∈ Icc 0 ψ, supportFn (Kstar θ) (be t) + supportFn D (be t + π) = 1

/-- `ρ_β ≤ 1` a.e. on `[0, ψ]` from `ρ_α ≤ 1` a.e. on `[θ − ψ, θ]` and the symmetry of (G1). -/
theorem rhoBe_le_of_symm {ψ : ℝ} {K : Set ℝ²} (hψ : ψ ≤ θ)
    (hsym : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoAl θ K t = rhoBe K (θ - t))
    (hle : ∀ᵐ t ∂(volume.restrict (Icc (θ - ψ) θ)), rhoAl θ K t ≤ 1) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 ψ)), rhoBe K t ≤ 1 := by
  have hψ0 : ∀ᵐ t ∂(volume.restrict (Icc (θ - ψ) θ)), rhoBe K (θ - t) ≤ 1 := by
    by_cases h0 : 0 ≤ ψ
    · have hs := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (by linarith) le_rfl : Icc (θ - ψ) θ ⊆ Icc 0 θ) hsym
      filter_upwards [hs, hle] with t h1 h2
      linarith
    · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
  rw [ae_restrict_iff' measurableSet_Icc] at hψ0 ⊢
  have h' := (Measure.measurePreserving_sub_left volume θ).quasiMeasurePreserving.ae hψ0
  filter_upwards [h'] with t ht htI
  have := ht ⟨by linarith [htI.2], by linarith [htI.1]⟩
  rwa [sub_sub_cancel] at this

/-- **Lemma 19.3.4** (first variation at the reference triple), from Proposition 19.3.2, the
membership and joins of Lemma 19.3.3(c), `ρ_α ≤ 1` on the tail (Lemma 19.3.3(a)) and the
length measures of the tails (`TailLength`), by Proposition 9.6.5 and Corollary 9.6.6. -/
theorem lem1934_of {ψ : ℝ} {B D : Set ℝ²} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (h32 : Prop1932 θ ψ)
    (hmem : InTriplesI θ (phiG θ) (θ - phiG θ) (Kstar θ) B D)
    (hyB : vtxP B (al θ (phiG θ) + π) = innerC θ (Kstar θ) (phiG θ))
    (hyD : vtxM D (be (θ - phiG θ) + π) = innerC θ (Kstar θ) (θ - phiG θ))
    (hle : ∀ᵐ t ∂(volume.restrict (Icc (θ - ψ) θ)), rhoAl θ (Kstar θ) t ≤ 1)
    (hT : TailLength θ ψ B D) : Lem1934 θ B D := by
  intro K' B' D' hP' d hd
  have h1 := hasDerivWithinAt_QθI_mix hθ1 hθ2 hmem hP'
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  rw [hu.eq_deriv _ hd h1, Qmix_sub_two_mul_QθI hθ1 hθ2 h32.phi_pos h32.phi_lt hmem hyB hyD hP']
  have hψθ : ψ ≤ θ := by linarith [h32.psi_lb, h32.phi_pos]
  exact firstVarθ_nonpos_of_tails hθ2 h32.phi_pos h32.phi_lt hmem h32.regular hP' h32.psi_lb
    (by linarith [h32.psi_lb]) h32.dens_al h32.dens_be hle
    (rhoBe_le_of_symm hψθ h32.symm_rho hle) hT.sigB hT.sigD hT.contactB hT.contactD

end AngledSofa.Obtuse.PatternI
