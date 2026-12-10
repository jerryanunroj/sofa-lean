import SofaProof.Acute.Uniq2Rigid
import SofaProof.Acute.Eq12PenBasic
import SofaProof.Assembly

/-!
# Lemma 12.2.2 (the maximum value), as printed

Fix `0 < ω ≤ θ ≤ π/2` (`Acute.Setup θ ω`).

**Definition 12.2.1.** `µ_ω = sup {A(K) : K ∈ K_ω}`. An ω-cap `K*` is a maximizer if
`A(K*) = µ_ω`.

**Lemma 12.2.2 (The maximum value).**
(a) `µ_ω` is attained, `(π − ε)/2 ≤ µ_ω ≤ µ(θ)`, and `µ_θ = µ(θ)`.
(b) If `K*` is a maximizer, so is `RK*`.
(c) Let `S` be a sofa rotating by `ω` in standard position (Definition 5.2.1) with
    `|S| = µ(θ)`. Then its cap `K = C(S)` is a maximizer, `A(K) = µ_ω = µ(θ)`, `N(K) ⊆ K`, and
    `S ⊆ K ∖ N(K)`.

## Conventions

* `µ_ω` is `muOmega θ ω`, the real supremum `sSup {A(K) : K ∈ K_ω}` (`K_ω` is the class of
  ω-caps `Acute.IsCapθ θ ω`, `A` is `Acute.areaθ`). The supremum is finite because
  `A(K) ≤ µ(θ) < ∞`; `µ(θ)` is `sofaConstant θ` (an extended real, finite here:
  `sofaConstant_ne_top_acute`), compared through `ENNReal.toReal`.
* "Maximizer" is `Acute.IsMaxCapθ θ ω K` ("`A(K') ≤ A(K)` for every ω-cap `K'`");
  `isMaxCapθ_iff_muOmega` proves that it is the printed "`A(K*) = µ_ω`".
* `ε = θ − ω`; `R` is `Acute.mirrorθ θ ω`; `C(S)` is `Acute.capOf θ ω S`, `N(K)` is
  `Acute.nicheθ θ ω K`, standard position is `Acute.IsStdSofa θ ω S`.

## Proof of the lower bound

As printed: the polygon cap `K₁` of the proof of Theorem 6.3.3 (all prescribed supports equal
to one) contains the sector of the unit disc in the fan `Υ`, of area `(π − ε)/2`
(`le_volume_unitSector`, computed in polar coordinates), and has an empty polygon niche, so
`A_{Θ_n}(K₁) ≥ (π − ε)/2`. A balanced maximum cap is the limit of maximum polygon caps `K_n`
with `A_{Θ_n}(K_n) ≥ A_{Θ_n}(K₁)` and `A_{Θ_n}(K_n) → A(K)` (Theorem 6.6.3(c)).

## Main statements

* `muOmega`, `isMaxCapθ_iff_muOmega`: Definition 12.2.1.
* `lemma1222a`, `lemma1222b`, `lemma1222c_full`, and `lemma1222_full` (all three parts).
-/

noncomputable section

open Real Set MeasureTheory Filter Topology Sofa
open scoped RealInnerProductSpace ENNReal

namespace AngledSofa.Paper

open AngledSofa.Acute

/-- **Definition 12.2.1.** `µ_ω = sup {A(K) : K ∈ K_ω}`. -/
def muOmega (θ ω : ℝ) : ℝ := sSup (areaθ θ ω '' {K | IsCapθ θ ω K})

namespace Ch12J

def coordE : ℝ² ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem coordE_apply (z : ℝ²) : coordE z = (z 0, z 1) := rfl

theorem measurePreserving_coordE : MeasurePreserving coordE volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)

/-- The unit sector of angle `π − ε` in the fan, in coordinates. -/
theorem le_volume_sectorC {ε : ℝ} (hε0 : 0 ≤ ε) (hεπ : ε < π) :
    ENNReal.ofReal ((π - ε) / 2) ≤
      volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ 0 ≤ q.2 ∧ 0 ≤ q.1 * sin ε + q.2 * cos ε} := by
  set T : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1 ∧ 0 ≤ q.2 ∧ 0 ≤ q.1 * sin ε + q.2 * cos ε}
  have hTm : MeasurableSet T := by
    refine IsClosed.measurableSet ?_
    show IsClosed ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} ∩ ({q : ℝ × ℝ | 0 ≤ q.2} ∩
      {q : ℝ × ℝ | 0 ≤ q.1 * sin ε + q.2 * cos ε}))
    exact (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop)))
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ico 0 (π - ε)
  have hST : S ⊆ polarCoord.target := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    exact ⟨hr.1, ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2]⟩⟩
  have hSin : ∀ p ∈ S, polarCoord.symm p ∈ T := by
    rintro ⟨r, φ⟩ ⟨⟨hr0, hr1⟩, hφ0, hφ1⟩
    simp only [polarCoord_symm_apply, T, mem_ofPred_eq]
    refine ⟨?_, ?_, ?_⟩
    · have : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
        have := sin_sq_add_cos_sq φ; nlinarith
      rw [this]; nlinarith
    · exact mul_nonneg hr0.le (sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith))
    · have e : r * cos φ * sin ε + r * sin φ * cos ε = r * sin (φ + ε) := by
        rw [sin_add]; ring
      rw [e]
      exact mul_nonneg hr0.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have h1 : volume T = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • T.indicator 1 (polarCoord.symm p) := by
    rw [lintegral_comp_polarCoord_symm, lintegral_indicator_one hTm]
  have h2 : ∫⁻ p in S, ENNReal.ofReal p.1 ≤ ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • T.indicator 1 (polarCoord.symm p) := by
    calc ∫⁻ p in S, ENNReal.ofReal p.1
        = ∫⁻ p in S, ENNReal.ofReal p.1 • T.indicator 1 (polarCoord.symm p) := by
          refine setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ico) fun p hp => ?_
          rw [indicator_of_mem (hSin p hp)]; simp
      _ ≤ _ := lintegral_mono_set hST
  have h3 : ∫⁻ p in S, ENNReal.ofReal p.1 = ENNReal.ofReal ((π - ε) / 2) := by
    rw [show S = Ioc (0 : ℝ) 1 ×ˢ Ico 0 (π - ε) from rfl, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
    have := lintegral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (ν := volume.restrict (Ico (0 : ℝ) (π - ε))) (f := fun x => ENNReal.ofReal x)
      (g := fun _ => 1) (by fun_prop) aemeasurable_const
    simp only [mul_one] at this
    rw [this, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ico]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← ENNReal.ofReal_mul (by
        exact setIntegral_nonneg measurableSet_Ioc fun x hx => hx.1.le)]
      congr 1
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
      ring
    · exact (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => hx.1.le)
  rw [h1, ← h3]
  exact h2


end Ch12J

open Ch12J

variable {θ ω : ℝ}

/-- `µ(θ) < ∞` for `0 < θ ≤ π/2` (`µ(θ) = |G_θ|`, `G_θ` compact). -/
theorem sofaConstant_ne_top_acute (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : sofaConstant θ ≠ ⊤ := by
  have ab := acuteBounds_of acuteParameters acuteBoundsBelow
  obtain ⟨m, hm⟩ := isMovingSofa_G acuteParameters ab hθ0 hθ1
  rw [sofaConstant_eq_volume_G acuteParameters ab hθ0 hθ1]
  exact (hm.isCompact hθ0 (by linarith [pi_pos])).measure_lt_top.ne

/-- The unit sector `{‖p‖ ≤ 1} ∩ Υ` of the fan has area at least `(π − ε)/2`. -/
theorem le_volume_unitSector (hs : Setup θ ω) :
    ENNReal.ofReal ((π - (θ - ω)) / 2) ≤ volume {p : ℝ² | ‖p‖ ≤ 1 ∧ p ∈ fanθ θ ω} := by
  have hε0 : 0 ≤ θ - ω := by linarith [hs.ω_le]
  have hεπ : θ - ω < π := by linarith [hs.θ_le, hs.ω_pos, pi_pos]
  refine (le_volume_sectorC hε0 hεπ).trans ?_
  rw [← (measurePreserving_coordE.symm).measure_preimage_equiv]
  refine measure_mono fun q hq => ?_
  obtain ⟨h1, h2, h3⟩ := hq
  set p := coordE.symm q
  have hp : (p 0, p 1) = q := by rw [← coordE_apply, MeasurableEquiv.apply_symm_apply]
  have hp0 : p 0 = q.1 := by rw [← hp]
  have hp1 : p 1 = q.2 := by rw [← hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, hp0, hp1]
    exact Real.sqrt_le_one.mpr h1
  · rw [hp1]; exact h2
  · rw [inner_u_al, hp0, hp1]; exact h3

/-- The polygon cap with all supports one has `A_Θ ≥ (π − ε)/2` (proof of Theorem 6.3.3). -/
theorem le_polyArea_one {Θ : Finset ℝ} (hP : PolySetupθ θ ω Θ) :
    (π - (θ - ω)) / 2 ≤ polyAreaθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := by
  have hK₁ : IsPolyCapθ θ ω Θ (capHθ θ ω Θ (fun _ => 1)) := isPolyCap_oneθ hP
  refine le_trans ?_ (le_trans (areaH_le_areaH_supportFnθ hP rfl rfl hK₁)
    (le_of_eq (polyAreaθ_eq_areaHθ hP hK₁.1).symm))
  rw [areaH_eqθ hP, nicheH_one_eq_emptyθ hP, measureReal_empty, sub_zero]
  have hsub : {p : ℝ² | ‖p‖ ≤ 1 ∧ p ∈ fanθ θ ω} ⊆ capHθ θ ω Θ (fun _ => 1) := by
    rintro p ⟨hp1, hpf⟩
    refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s _ => ?_⟩
    · rw [sub_self]
      rcases mem_fanθFin.1 hs with rfl | rfl
      · exact hpf.2
      · rw [inner_u_pi_div_two]; exact hpf.1
    · have := real_inner_le_norm p (u s)
      rw [norm_u, mul_one] at this
      linarith
  have hfin : volume (capHθ θ ω Θ (fun _ => 1)) ≠ ⊤ := hK₁.1.isCompact.measure_lt_top.ne
  have h := (le_volume_unitSector hP.setup).trans (measure_mono hsub)
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h

/-- The area of every ω-cap is at most `µ(θ)` (real form). -/
theorem bddAbove_areaθ (hs : Setup θ ω) : BddAbove (areaθ θ ω '' {K | IsCapθ θ ω K}) := by
  refine ⟨(sofaConstant θ).toReal, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact areaθ_le_toReal_sofaConstant hs (sofaConstant_ne_top_acute hs.θ_pos hs.θ_le) hK

/-- `A(K) ≤ µ_ω` for every ω-cap. -/
theorem areaθ_le_muOmega (hs : Setup θ ω) {K : Set ℝ²} (hK : IsCapθ θ ω K) :
    areaθ θ ω K ≤ muOmega θ ω :=
  le_csSup (bddAbove_areaθ hs) ⟨K, hK, rfl⟩

/-- **Definition 12.2.1**: `IsMaxCapθ` is the printed "`K*` is an ω-cap with `A(K*) = µ_ω`". -/
theorem isMaxCapθ_iff_muOmega (hs : Setup θ ω) {K : Set ℝ²} :
    IsMaxCapθ θ ω K ↔ IsCapθ θ ω K ∧ areaθ θ ω K = muOmega θ ω := by
  constructor
  · intro h
    refine ⟨h.1, le_antisymm (areaθ_le_muOmega hs h.1) ?_⟩
    refine csSup_le ⟨_, K, h.1, rfl⟩ ?_
    rintro _ ⟨K', hK', rfl⟩
    exact h.2 K' hK'
  · rintro ⟨hK, he⟩
    exact ⟨hK, fun K' hK' => he ▸ areaθ_le_muOmega hs hK'⟩

/-- **Lemma 12.2.2(a)**, attainment: a maximizer exists (a balanced maximum cap,
Theorem 6.6.3). -/
theorem exists_isMaxCapθ (hs : Setup θ ω) : ∃ K, IsMaxCapθ θ ω K := by
  obtain ⟨B, hB⟩ := thm663a θ ω hs
  exact ⟨B, hB.1, fun K' hK' => thm663c θ ω B K' hs hB hK'⟩

/-- **Lemma 12.2.2(a)**, lower bound: `(π − ε)/2 ≤ µ_ω`. -/
theorem le_muOmega (hs : Setup θ ω) : (π - (θ - ω)) / 2 ≤ muOmega θ ω := by
  obtain ⟨Kb, hcap, n, Ks, hmono, hn, hKs, hlim⟩ := exists_isBalancedMaxCapθ hs
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
  have htend := tendsto_polyAreaθ hs hcap hmono (fun i => (hn i).1) hKs hlim
  have hq : ∀ i, (π - (θ - ω)) / 2 ≤ polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i) := fun i =>
    le_trans (le_polyArea_one (hP i)) ((hKs i).2.2 _ (isPolyCap_oneθ (hP i)))
  exact (ge_of_tendsto' htend hq).trans (areaθ_le_muOmega hs hcap)

/-- **Lemma 12.2.2(a)**, upper bound: `µ_ω ≤ µ(θ)`. -/
theorem muOmega_le (hs : Setup θ ω) : muOmega θ ω ≤ (sofaConstant θ).toReal :=
  csSup_le ⟨_, _, (exists_isMaxCapθ hs).choose_spec.1, rfl⟩ (by
    rintro _ ⟨K, hK, rfl⟩
    exact areaθ_le_toReal_sofaConstant hs (sofaConstant_ne_top_acute hs.θ_pos hs.θ_le) hK)

/-- **Lemma 12.2.2(a)**, the full turn: `µ_θ = µ(θ)`. -/
theorem muOmega_self (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    muOmega θ θ = (sofaConstant θ).toReal := by
  have hs := setup_self hθ0 hθ1
  obtain ⟨K, hK⟩ := exists_isMaxCapθ hs
  rw [← ((isMaxCapθ_iff_muOmega hs).1 hK).2]
  exact areaθ_eq_toReal_of_isMaxCapθ hθ0 hθ1 (sofaConstant_ne_top_acute hθ0 hθ1) hK

/-- **Lemma 12.2.2(a)** (the maximum value). For `0 < ω ≤ θ ≤ π/2`: `µ_ω` is attained,
`(π − ε)/2 ≤ µ_ω ≤ µ(θ)` (with `µ(θ) < ∞`), and `µ_θ = µ(θ)`. -/
theorem lemma1222a (hs : Setup θ ω) :
    (∃ K, IsCapθ θ ω K ∧ areaθ θ ω K = muOmega θ ω) ∧
      (π - (θ - ω)) / 2 ≤ muOmega θ ω ∧ sofaConstant θ ≠ ⊤ ∧
      muOmega θ ω ≤ (sofaConstant θ).toReal ∧
      ENNReal.ofReal (muOmega θ θ) = sofaConstant θ := by
  have hfin := sofaConstant_ne_top_acute hs.θ_pos hs.θ_le
  obtain ⟨K, hK⟩ := exists_isMaxCapθ hs
  refine ⟨⟨K, (isMaxCapθ_iff_muOmega hs).1 hK⟩, le_muOmega hs, hfin, muOmega_le hs, ?_⟩
  rw [muOmega_self hs.θ_pos hs.θ_le, ENNReal.ofReal_toReal hfin]

/-- **Lemma 12.2.2(b).** If `K*` is a maximizer, so is `RK*`. -/
theorem lemma1222b {K : Set ℝ²} (hK : IsMaxCapθ θ ω K) : IsMaxCapθ θ ω (mirrorθ θ ω '' K) :=
  hK.image_mirrorθ

/-- **Lemma 12.2.2(c).** Let `S` be a sofa rotating by `ω` in standard position with
`|S| = µ(θ)`. Then its cap `K = C(S)` is a maximizer, `A(K) = µ_ω = µ(θ)`, `N(K) ⊆ K` and
`S ⊆ K ∖ N(K)`. -/
theorem lemma1222c_full (hs : Setup θ ω) {S : Set ℝ²} (hS : IsStdSofa θ ω S)
    (hvol : volume S = sofaConstant θ) :
    IsMaxCapθ θ ω (capOf θ ω S) ∧ areaθ θ ω (capOf θ ω S) = muOmega θ ω ∧
      muOmega θ ω = (sofaConstant θ).toReal ∧
      nicheθ θ ω (capOf θ ω S) ⊆ capOf θ ω S ∧
      S ⊆ capOf θ ω S \ nicheθ θ ω (capOf θ ω S) := by
  obtain ⟨hmax, hA, hN, hSK⟩ := lemma1222c hs hS hvol
  have hμ := ((isMaxCapθ_iff_muOmega hs).1 hmax).2
  exact ⟨hmax, hμ, hμ.symm.trans hA, hN, hSK⟩

/-- **Lemma 12.2.2 (The maximum value)**, all three parts, for `0 < ω ≤ θ ≤ π/2`. -/
theorem lemma1222_full (hs : Setup θ ω) :
    ((∃ K, IsCapθ θ ω K ∧ areaθ θ ω K = muOmega θ ω) ∧
      (π - (θ - ω)) / 2 ≤ muOmega θ ω ∧ sofaConstant θ ≠ ⊤ ∧
      muOmega θ ω ≤ (sofaConstant θ).toReal ∧
      ENNReal.ofReal (muOmega θ θ) = sofaConstant θ) ∧
    (∀ K, IsMaxCapθ θ ω K → IsMaxCapθ θ ω (mirrorθ θ ω '' K)) ∧
    (∀ S, IsStdSofa θ ω S → volume S = sofaConstant θ →
      IsMaxCapθ θ ω (capOf θ ω S) ∧ areaθ θ ω (capOf θ ω S) = muOmega θ ω ∧
        muOmega θ ω = (sofaConstant θ).toReal ∧
        nicheθ θ ω (capOf θ ω S) ⊆ capOf θ ω S ∧
        S ⊆ capOf θ ω S \ nicheθ θ ω (capOf θ ω S)) :=
  ⟨lemma1222a hs, fun _ hK => lemma1222b hK, fun _ hS hvol => lemma1222c_full hs hS hvol⟩

end AngledSofa.Paper
