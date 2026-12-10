import SofaProof.Acute.Thm1041Max
import SofaProof.Acute.ArmConv

/-!
# The optimality criterion of Chapter 9: Corollary 9.6.6 and Lemma 9.1.1

This file reduces `Ch9BalanceCriterion` (stated in `Thm1041Max.lean`) to one named statement,
`Thm964Prop965`: concavity of `Q_θ` on `L_θ` (Theorem 9.6.4) together with the first variation
formula (Proposition 9.6.5), combined in the form that Lemma 9.1.1 uses,

  `Q_θ(K*, B*, D*) ≤ Q_θ(K, B, D) + DQ_θ(K, B, D; K*, B*, D*)`,

for `(K, B, D), (K*, B*, D*) ∈ L_θ` with `X_B = q^R`, `Y_D = q^L`. Here `DQ_θ` is the right-hand
side of Proposition 9.6.5 (`firstVarθ`):

  `DQ_θ = ∫_J δh dσ_K − ∫_φ^{θ−φ} (G δa + F δb) dt + ∫_{(φ,θ)} δp dσ̆_B + ∫_{(0,θ−φ)} δr dσ̆_D`.

(Concavity on the segment from `x` to `y` gives `f(y) − f(x) ≤ Df(x; y)`; this is the "conversely"
half of the proof of Lemma 9.1.1.)

The rest is proved here: **Corollary 9.6.6** (`firstVarθ_nonpos`). With no atoms at `α(0)`,
`β(θ)` and the top support fixed, `∫_J δh dσ_K = ∫ δa dσ^α_K + ∫ δb dσ^β_K`; substituting the
balance (9.5) cancels the core terms and leaves `∫ (δa + δp) dσ̆_B + ∫ (δb + δr) dσ̆_D`, which is
nonpositive because `a + p = 1` `σ̆_B`-a.e. and `a* + p* ≤ 1` (and likewise for `D`).

## Main statements

* `firstVarθ`: the first variation of Proposition 9.6.5.
* `Thm964Prop965`: Theorem 9.6.4 with Proposition 9.6.5, in the form used by Lemma 9.1.1.
* `firstVarθ_nonpos`: Corollary 9.6.6.
* `ch9BalanceCriterion_of : Thm964Prop965 → Ch9BalanceCriterion` and
  `thm1041Max_of_thm964Prop965`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter SideLimit
open scoped RealInnerProductSpace ENNReal

/-- **Proposition 9.6.5**, the right-hand side: the first variation of `Q_θ` at `(K, B, D)`
toward `(K*, B*, D*)`, with `δ` the change of each support function, `a = h_K ∘ α`,
`b = h_K ∘ β`, `p = h_B(α + π)`, `r = h_D(β + π)`, `F = (f − τ)/s`, `G = (g − τ)/s`, and
`J = α([0, θ]) ∪ β([0, θ]) = [α(0), β(θ)]`. -/
def firstVarθ (θ φ : ℝ) (K B D K' B' D' : Set ℝ²) : ℝ :=
  (∫ ψ in Icc (al θ 0) (be θ), (supportFn K' ψ - supportFn K ψ) ∂(sigmaK K)) -
    (∫ t in φ..(θ - φ), (capArmG θ K t * (supportFn K' (al θ t) - supportFn K (al θ t)) +
      capArmF θ K t * (supportFn K' (be t) - supportFn K (be t)))) +
    (∫ t, (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ∂(brSigB θ φ B)) +
    (∫ t, (supportFn D' (be t + π) - supportFn D (be t + π)) ∂(brSigD θ φ D))

/-- **Theorem 9.6.4 and Proposition 9.6.5**, in the form used by Lemma 9.1.1: `Q_θ` is a concave
quadratic on `L_θ` (Theorem 9.6.4), and at a triple `(K, B, D) ∈ L_θ` with `X_B = q^R` and
`Y_D = q^L` its right derivative toward `(K*, B*, D*) ∈ L_θ` is `firstVarθ`
(Proposition 9.6.5). Concavity on the segment then gives
`Q_θ(K*, B*, D*) − Q_θ(K, B, D) ≤ DQ_θ(K, B, D; K*, B*, D*)` (proof of Lemma 9.1.1). -/
def Thm964Prop965 : Prop :=
  ∀ θ φ (K B D : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    InTriples θ φ K B D → vtxP B (al θ φ + π) = innerC θ K φ →
      vtxM D (be (θ - φ) + π) = innerC θ K (θ - φ) →
      ∀ K' B' D' : Set ℝ², InTriples θ φ K' B' D' →
        Qθ θ φ K' B' D' ≤ Qθ θ φ K B D + firstVarθ θ φ K B D K' B' D'

namespace BalCrit

variable {θ φ : ℝ} {K B D K' B' D' : Set ℝ²}

/-! ## Measure-theoretic helpers -/

theorem integrable_of_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

theorem preimage_sub_Ioo (c a b : ℝ) :
    (fun ψ : ℝ => ψ - c) ⁻¹' Ioo a b = Ioo (a + c) (b + c) := by
  ext ψ; simp only [mem_preimage, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isFiniteMeasure_map_sub_restrict {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty)
    (c a b : ℝ) :
    IsFiniteMeasure (((sigmaK S).map (fun ψ => ψ - c)).restrict (Ioo a b)) := by
  refine isFiniteMeasure_restrict.2 ?_
  rw [Measure.map_apply (measurable_sub_const c) measurableSet_Ioo, preimage_sub_Ioo]
  exact ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hS hne (a + c) (b + c))
    (measure_mono Ioo_subset_Ioc_self)

/-- Integrals against a translated measure. -/
theorem integral_map_sub_restrict (μ : Measure ℝ) (f : ℝ → ℝ) (c a b : ℝ) :
    ∫ t, f t ∂((μ.map (fun ψ => ψ - c)).restrict (Ioo a b)) =
      ∫ ψ in Ioo (a + c) (b + c), f (ψ - c) ∂μ := by
  rw [Measure.restrict_map (measurable_sub_const c) measurableSet_Ioo, preimage_sub_Ioo]
  exact (MeasurableEquiv.subRight c).measurableEmbedding.integral_map _

theorem isFiniteMeasure_coreDens {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t, |g t| ≤ C) (θ φ : ℝ) : IsFiniteMeasure (coreDens θ φ g) := by
  unfold coreDens
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact (integrable_of_abs_le hg C hC).hasFiniteIntegral

theorem integral_coreDens {g : ℝ → ℝ} (hg : Measurable g) (f : ℝ → ℝ) (θ φ : ℝ) :
    ∫ t, f t ∂(coreDens θ φ g) = ∫ t in Icc φ (θ - φ), max (g t) 0 * f t := by
  unfold coreDens
  have hm : Measurable (fun t => ENNReal.ofReal (g t)) := ENNReal.measurable_ofReal.comp hg
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-! ## Measurability and bounds of the data -/

theorem measurable_armFp (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    Measurable (armFp θ K) := by
  have he : armFp θ K = fun t => ⟪outerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t) :=
    funext (armFp_eq θ K)
  rw [he]
  refine Measurable.sub ?_ ((measurable_edgeMax hK hne).comp (by unfold al; fun_prop))
  exact ((continuous_outerC' hK hne θ).inner
    (continuous_v.comp (by unfold al; fun_prop))).measurable

theorem abs_armFp_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : |armFp θ K t| ≤ 2 * R / sin θ + R := by
  refine (abs_inner_v_le _ _).trans ((norm_sub_le _ _).trans ?_)
  linarith [norm_outerC_le hθ hK hne hR t, hR _ (vtxP_mem hK hne (al θ t))]

theorem measurable_capArmG (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    Measurable (capArmG θ K) :=
  ((measurable_armGp hK hne θ).sub_const _).div_const _

theorem measurable_capArmF (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    Measurable (capArmF θ K) :=
  ((measurable_armFp hK hne θ).sub_const _).div_const _

theorem abs_capArmG_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) :
    |capArmG θ K t| ≤ (2 * R / sin θ + R + |tan (θ / 2)|) / sin θ := by
  rw [capArmG, abs_div, abs_of_pos hθ]
  gcongr
  exact (abs_sub _ _).trans (by linarith [abs_armGp_le hθ hK hne hR t])

theorem abs_capArmF_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) :
    |capArmF θ K t| ≤ (2 * R / sin θ + R + |tan (θ / 2)|) / sin θ := by
  rw [capArmF, abs_div, abs_of_pos hθ]
  gcongr
  exact (abs_sub _ _).trans (by linarith [abs_armFp_le hθ hK hne hR t])

/-! ## One side of the balance -/

/-- One side of the substitution in Corollary 9.6.6: if `ν + G⁻ 𝟙_I dt = G⁺ 𝟙_I dt + ν'` then
`∫ f dν = ∫_I G f dt + ∫ f dν'`, for bounded measurable `f`, `G` and finite `ν`, `ν'`. -/
theorem integral_balance {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {G f : ℝ → ℝ} (hG : Measurable G) {C : ℝ} (hGC : ∀ t, |G t| ≤ C) (hf : Measurable f)
    {M : ℝ} (hfM : ∀ t, |f t| ≤ M) (θ φ : ℝ)
    (hbal : ν + coreDens θ φ (fun t => -G t) = coreDens θ φ G + ν') :
    ∫ t, f t ∂ν = (∫ t in Icc φ (θ - φ), G t * f t) + ∫ t, f t ∂ν' := by
  have hGn : Measurable (fun t => -G t) := hG.neg
  have hGnC : ∀ t, |(fun t => -G t) t| ≤ C := fun t => by
    simp only [abs_neg]; exact hGC t
  have := isFiniteMeasure_coreDens hG hGC θ φ
  have := isFiniteMeasure_coreDens hGn hGnC θ φ
  have hfi : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable f μ :=
    fun μ _ => integrable_of_abs_le hf M hfM
  have e := congrArg (fun μ => ∫ t, f t ∂μ) hbal
  rw [integral_add_measure (hfi _) (hfi _), integral_add_measure (hfi _) (hfi _),
    integral_coreDens hG, integral_coreDens hGn] at e
  have hIcc : IsFiniteMeasure (volume.restrict (Icc φ (θ - φ))) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint : ∀ g : ℝ → ℝ, Measurable g → (∀ t, |g t| ≤ C) →
      Integrable (fun t => max (g t) 0 * f t) (volume.restrict (Icc φ (θ - φ))) := by
    intro g hg hgC
    refine integrable_of_abs_le ((hg.max measurable_const).mul hf) (C * M) fun t => ?_
    rw [abs_mul]
    have h1 : |max (g t) 0| ≤ C := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hgC t)) ((abs_nonneg _).trans (hgC t))
    exact mul_le_mul h1 (hfM t) (abs_nonneg _) ((abs_nonneg _).trans (hGC 0))
  have hsplit : (∫ t in Icc φ (θ - φ), G t * f t) =
      (∫ t in Icc φ (θ - φ), max (G t) 0 * f t) -
        ∫ t in Icc φ (θ - φ), max (-G t) 0 * f t := by
    rw [← integral_sub (hint G hG hGC) (hint (fun t => -G t) hGn hGnC)]
    congr 1
    funext t
    rcases le_total 0 (G t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [hsplit]
  linarith

/-! ## Corollary 9.6.6 -/

theorem brSigB_eq (θ φ : ℝ) (B : Set ℝ²) :
    brSigB θ φ B = ((sigmaK B).map (fun ψ => ψ - (π + (π / 2 - θ)))).restrict (Ioo φ θ) := by
  unfold brSigB
  congr 2
  funext ψ; ring

theorem brSigD_eq (θ φ : ℝ) (D : Set ℝ²) :
    brSigD θ φ D = ((sigmaK D).map (fun ψ => ψ - (π + π / 2))).restrict (Ioo 0 (θ - φ)) := by
  unfold brSigD
  congr 2
  funext ψ; ring

/-- The difference of two support functions is measurable and bounded. -/
theorem dh_bounds {S S' : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) (hS' : IsCompact S')
    (hne' : S'.Nonempty) {R R' : ℝ} (hR : ∀ p ∈ S, ‖p‖ ≤ R) (hR' : ∀ p ∈ S', ‖p‖ ≤ R')
    (e : ℝ → ℝ) (he : Continuous e) :
    Measurable (fun t => supportFn S' (e t) - supportFn S (e t)) ∧
      ∀ t, |supportFn S' (e t) - supportFn S (e t)| ≤ R' + R := by
  refine ⟨(((continuous_supportFn hS' hne').comp he).sub
    ((continuous_supportFn hS hne).comp he)).measurable, fun t => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (abs_supportFn_le hS' hne' hR' _)
    (abs_supportFn_le hS hne hR _))

/-- **Corollary 9.6.6** (balance of contact lengths): under the contact balance (9.5) and the
contact conditions, the first variation toward any triple of `L_θ` is nonpositive. -/
theorem firstVarθ_nonpos (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hT : InTriples θ φ K B D) (hC : ContactBalance θ φ K B D) (hT' : InTriples θ φ K' B' D') :
    firstVarθ θ φ K B D K' B' D' ≤ 0 := by
  have hpi := pi_pos
  have hsθ : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hK := hT.injCap.isCap
  have hK' := hT'.injCap.isCap
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  have hK'c := hK'.isCompact
  have hK'ne := hK'.nonempty
  obtain ⟨R, -, hR⟩ := exists_radius hKc hKne
  obtain ⟨R', -, hR'⟩ := exists_radius hK'c hK'ne
  have hRB : ∀ p ∈ B, ‖p‖ ≤ R := fun p hp => hR p (hT.B_sub hp)
  have hRD : ∀ p ∈ D, ‖p‖ ≤ R := fun p hp => hR p (hT.D_sub hp)
  have hRB' : ∀ p ∈ B', ‖p‖ ≤ R' := fun p hp => hR' p (hT'.B_sub hp)
  have hRD' : ∀ p ∈ D', ‖p‖ ≤ R' := fun p hp => hR' p (hT'.D_sub hp)
  have hBc := hT.body_B.isCompact
  have hBne := hT.body_B.nonempty
  have hDc := hT.body_D.isCompact
  have hDne := hT.body_D.nonempty
  have hB'c := hT'.body_B.isCompact
  have hB'ne := hT'.body_B.nonempty
  have hD'c := hT'.body_D.isCompact
  have hD'ne := hT'.body_D.nonempty
  -- the data and their bounds
  set dh : ℝ → ℝ := fun ψ => supportFn K' ψ - supportFn K ψ with hdh
  set da : ℝ → ℝ := fun t => supportFn K' (al θ t) - supportFn K (al θ t) with hda
  set db : ℝ → ℝ := fun t => supportFn K' (be t) - supportFn K (be t) with hdb
  set dp : ℝ → ℝ := fun t => supportFn B' (al θ t + π) - supportFn B (al θ t + π) with hdp
  set dr : ℝ → ℝ := fun t => supportFn D' (be t + π) - supportFn D (be t + π) with hdr
  obtain ⟨mdh, bdh⟩ := dh_bounds hKc hKne hK'c hK'ne hR hR' id continuous_id
  obtain ⟨mda, bda⟩ := dh_bounds hKc hKne hK'c hK'ne hR hR' (al θ) (by unfold al; fun_prop)
  obtain ⟨mdb, bdb⟩ := dh_bounds hKc hKne hK'c hK'ne hR hR' be (by unfold be; fun_prop)
  obtain ⟨mdp, bdp⟩ := dh_bounds hBc hBne hB'c hB'ne hRB hRB' (fun t => al θ t + π)
    (by unfold al; fun_prop)
  obtain ⟨mdr, bdr⟩ := dh_bounds hDc hDne hD'c hD'ne hRD hRD' (fun t => be t + π)
    (by unfold be; fun_prop)
  have mG := measurable_capArmG hKc hKne θ
  have mF := measurable_capArmF hKc hKne θ
  have bG := abs_capArmG_le hsθ hKc hKne hR
  have bF := abs_capArmF_le hsθ hKc hKne hR
  -- finiteness of the measures
  have : IsFiniteMeasure (sigAl θ K) := isFiniteMeasure_map_sub_restrict hKc hKne _ _ _
  have : IsFiniteMeasure (sigBe θ K) := isFiniteMeasure_map_sub_restrict hKc hKne _ _ _
  have : IsFiniteMeasure (brSigB θ φ B) := by
    rw [brSigB_eq]; exact isFiniteMeasure_map_sub_restrict hBc hBne _ _ _
  have : IsFiniteMeasure (brSigD θ φ D) := by
    rw [brSigD_eq]; exact isFiniteMeasure_map_sub_restrict hDc hDne _ _ _
  have hfinK : ∀ a b : ℝ, IsFiniteMeasure ((sigmaK K).restrict (Ioo a b)) := fun a b =>
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hKc hKne a b)
      (measure_mono Ioo_subset_Ioc_self))
  have hfinI : IsFiniteMeasure (volume.restrict (Icc φ (θ - φ))) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  -- Step 1: the cap integral splits into the two arcs
  have hα : ∫ t, da t ∂(sigAl θ K) = ∫ ψ in Ioo (π / 2 - θ) (π / 2), dh ψ ∂(sigmaK K) := by
    unfold sigAl
    rw [integral_map_sub_restrict]
    have e1 : (0 : ℝ) + (π / 2 - θ) = π / 2 - θ := by ring
    have e2 : θ + (π / 2 - θ) = π / 2 := by ring
    rw [e1, e2]
    congr 1
    funext ψ
    simp only [hda, hdh, al, sub_add_cancel]
  have hβ : ∫ t, db t ∂(sigBe θ K) = ∫ ψ in Ioo (π / 2) (θ + π / 2), dh ψ ∂(sigmaK K) := by
    unfold sigBe
    rw [integral_map_sub_restrict, zero_add]
    congr 1
    funext ψ
    simp only [hdb, hdh, be, sub_add_cancel]
  have htop : dh (π / 2) = 0 := by
    simp only [hdh, hK.supp_top, hK'.supp_top, sub_self]
  have hcap : ∫ ψ in Icc (al θ 0) (be θ), dh ψ ∂(sigmaK K) =
      (∫ t, da t ∂(sigAl θ K)) + ∫ t, db t ∂(sigBe θ K) := by
    rw [hα, hβ]
    have hae : Icc (al θ 0) (be θ) =ᵐ[sigmaK K] Ioo (al θ 0) (be θ) :=
      (Ioo_ae_eq_Icc' hC.noAtom_left hC.noAtom_right).symm
    rw [setIntegral_congr_set hae, al_zero, show be θ = θ + π / 2 by simp [be]]
    have h1 : π / 2 - θ < π / 2 := by linarith
    have h2 : π / 2 < θ + π / 2 := by linarith
    have hint : ∀ a b : ℝ, IntegrableOn dh (Ioo a b) (sigmaK K) := fun a b => by
      have := hfinK a b
      exact integrable_of_abs_le mdh _ bdh
    have hint1 : IntegrableOn dh {π / 2} (sigmaK K) := by
      have : IsFiniteMeasure ((sigmaK K).restrict {π / 2}) :=
        isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
          (sigmaK_Ioc_ne_top hKc hKne (π / 2 - 1) (π / 2))
          (measure_mono (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)))
      exact integrable_of_abs_le mdh _ bdh
    have hIco : IntegrableOn dh (Ico (π / 2) (θ + π / 2)) (sigmaK K) := by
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
  -- Step 2: the balance (9.5)
  have hbα := integral_balance (ν := sigAl θ K) (ν' := brSigB θ φ B) mG bG mda bda θ φ
    hC.balance_al
  have hbβ := integral_balance (ν := sigBe θ K) (ν' := brSigD θ φ D) mF bF mdb bdb θ φ
    hC.balance_be
  -- Step 3: the core integral
  have hcore : (∫ t in φ..(θ - φ), (capArmG θ K t * da t + capArmF θ K t * db t)) =
      (∫ t in Icc φ (θ - φ), capArmG θ K t * da t) + ∫ t in Icc φ (θ - φ), capArmF θ K t * db t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine integral_add ?_ ?_
    · exact integrable_of_abs_le (mG.mul mda) _ fun t => by
        rw [abs_mul]; exact mul_le_mul (bG t) (bda t) (abs_nonneg _) ((abs_nonneg _).trans (bG t))
    · exact integrable_of_abs_le (mF.mul mdb) _ fun t => by
        rw [abs_mul]; exact mul_le_mul (bF t) (bdb t) (abs_nonneg _) ((abs_nonneg _).trans (bF t))
  -- Step 4: the tails
  have hB : (∫ t, da t ∂(brSigB θ φ B)) + ∫ t, dp t ∂(brSigB θ φ B) ≤ 0 := by
    rw [← integral_add (integrable_of_abs_le mda _ bda) (integrable_of_abs_le mdp _ bdp)]
    refine integral_nonpos_of_ae ?_
    have hmem : ∀ᵐ t ∂(brSigB θ φ B), t ∈ Ioo φ θ := by
      unfold brSigB; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem, hC.contactB] with t ht hc
    have hw := hT'.wallB t (Ioo_subset_Icc_self ht)
    show supportFn K' (al θ t) - supportFn K (al θ t) +
      (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ≤ 0
    linarith
  have hD : (∫ t, db t ∂(brSigD θ φ D)) + ∫ t, dr t ∂(brSigD θ φ D) ≤ 0 := by
    rw [← integral_add (integrable_of_abs_le mdb _ bdb) (integrable_of_abs_le mdr _ bdr)]
    refine integral_nonpos_of_ae ?_
    have hmem : ∀ᵐ t ∂(brSigD θ φ D), t ∈ Ioo 0 (θ - φ) := by
      unfold brSigD; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem, hC.contactD] with t ht hc
    have hw := hT'.wallD t (Ioo_subset_Icc_self ht)
    show supportFn K' (be t) - supportFn K (be t) +
      (supportFn D' (be t + π) - supportFn D (be t + π)) ≤ 0
    linarith
  -- assemble
  have hfv : firstVarθ θ φ K B D K' B' D' =
      (∫ ψ in Icc (al θ 0) (be θ), dh ψ ∂(sigmaK K)) -
        (∫ t in φ..(θ - φ), (capArmG θ K t * da t + capArmF θ K t * db t)) +
        (∫ t, dp t ∂(brSigB θ φ B)) + ∫ t, dr t ∂(brSigD θ φ D) := rfl
  rw [hfv, hcap, hcore, hbα, hbβ]
  linarith

end BalCrit

/-- **The optimality criterion of Chapter 9**, from Theorem 9.6.4 and Proposition 9.6.5
(`Thm964Prop965`), Corollary 9.6.6 (`BalCrit.firstVarθ_nonpos`) and Lemma 9.1.1. -/
theorem ch9BalanceCriterion_of (h : Thm964Prop965) : Ch9BalanceCriterion := by
  intro θ φ K B D hθ0 hθ1 hφ0 hφθ hT hC K' B' D' hT'
  have h1 := h θ φ K B D hθ0 hθ1 hφ0 hφθ hT hC.joinB hC.joinD K' B' D' hT'
  have h2 := BalCrit.firstVarθ_nonpos hθ0 hθ1 hφ0 hφθ hT hC hT'
  linarith

/-- **Theorem 10.4.1** (maximality), with the Chapter 9 criterion reduced to `Thm964Prop965`. -/
theorem thm1041Max_of_thm964Prop965 (h : Thm964Prop965) (h947 : Thm947) (hinj : FiveInjCap)
    (hbal : FiveContactBalance) : Thm1041Max :=
  thm1041Max_of (ch9BalanceCriterion_of h) h947 hinj hbal

end AngledSofa.Acute
