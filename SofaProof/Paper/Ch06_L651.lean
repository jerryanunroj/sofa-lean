import SofaProof.Acute.Defect

/-!
# Lemma 6.5.1, as printed

**Lemma 6.5.1.** For a polygon cap `K` put `d_K(φ) = σ_K({φ}) − τ_K(φ)` and
`E_Θ(K) = Σ_{φ ∈ Θ⋄} d_K(φ)⁺`. Then `Σ_φ d_K(φ) v_φ = 0` and `sin φ |d_K(φ)| ≤ E_Θ(K)` at every
normal in `Θ⋄`. In particular an unbalanced cap has a positive defect at some normal.

## Formalization

`d_K` is `Acute.defectθ`, `E_Θ(K)` is `Acute.totalDefectθ`, and polygon caps are
`Acute.IsPolyCapθ` under the standing hypotheses `PolySetupθ θ ω Θ` of Chapter 6
(`0 < ω ≤ θ ≤ π/2`, `Θ` an angle set). The repository had the first component
`Σ (σ − τ) sin φ = 0` (`Acute.sum_sigmaH_sub_tauHθ`). This file adds the second component
(`sum_sigmaH_sub_tauHθ_mul_cos`, `sum_defectθ_mul_cos`), the vector identity
(`sum_defectθ_smul_v`), the bound `sin φ |d_K(φ)| ≤ E_Θ(K)` (`sin_mul_abs_defectθ_le`), the
positive-defect sentence (`exists_defectθ_pos`), and the combined statement `lemma651`.

## Proof

The first component is the printed argument, `Σ (τ − σ) sin φ = 0`. The printed proof obtains
both components from the traversal of `δK` and of the polyline from `V_R` to `V_L`. Here the
second component is proved in the graph form of Section 6.5. Translating every support value by
`h ↦ h + x · u_φ` along the `x`-axis shows that, off the finite tie set,
`d/dx A(x) = −Σ_t cos t · ∂_t A(x)`, where `A(x)` is the integrand of `A_Θ(h)`
(`l651_hasDerivAt_areaIntegrand`). The integrand vanishes outside a window `[−M, M]`, so the
fundamental theorem of calculus (with a countable exceptional set) gives
`Σ_t cos t ∫ ∂_t A = 0`, and `∫ ∂_t A = σ(t) − τ(t)` (`Acute.integral_dIntegrandθ`). The bound
follows as printed: the positive and negative parts of `Σ d_K(φ) sin φ = 0` have equal mass,
each at most `E_Θ(K)` since `sin φ ≤ 1`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

section Graph

variable (hP : PolySetupθ θ ω Θ) {h : ℝ → ℝ} {x : ℝ}
include hP

omit hP in
theorem l651_not_mem_tieSet0 (hx : x ∉ tieAllθ θ ω Θ h) :
    x ∉ tieSet (diamondθFin θ ω Θ) (famA0 h) famBs := by
  rintro ⟨s, hs, s', hs', hne, he⟩
  refine hx ⟨(s, 0), mem_famSθ.2 ⟨hs, Nat.zero_le _⟩, (s', 0), mem_famSθ.2 ⟨hs', Nat.zero_le _⟩,
    fun h' => hne (Prod.ext_iff.1 h').1, ?_⟩
  rw [famA0_add, famA0_add] at he
  rw [famA_add_famB, famA_add_famB]
  simpa using he

omit hP in
theorem l651_not_mem_tieSet1 (hx : x ∉ tieAllθ θ ω Θ h) :
    x ∉ tieSet (diamondθFin θ ω Θ) (famA1 h) famBs := by
  rintro ⟨s, hs, s', hs', hne, he⟩
  refine hx ⟨(s, 1), mem_famSθ.2 ⟨hs, le_rfl⟩, (s', 1), mem_famSθ.2 ⟨hs', le_rfl⟩,
    fun h' => hne (Prod.ext_iff.1 h').1, ?_⟩
  rw [famA1_add, famA1_add] at he
  rw [famA_add_famB, famA_add_famB]
  simpa using he

omit hP in
/-- Off the tie set, the cotangent-weighted sum of the active indicators of a continuous
selection is minus its slope. -/
theorem l651_sum_cos_indicator {g : ℝ → ℝ} {a : ℝ → ℝ} (hx : x ∉ tieSet (diamondθFin θ ω Θ) a famBs)
    {s₀ : ℝ} (hs₀ : s₀ ∈ diamondθFin θ ω Θ) (hact : x ∈ activeSet g a famBs s₀) :
    ∑ t ∈ diamondθFin θ ω Θ, cos t * (activeSet g a famBs t).indicator (fun _ => (sin t)⁻¹) x =
      -famBs s₀ := by
  rw [Finset.sum_eq_single s₀]
  · rw [indicator_of_mem hact, famBs]; field_simp
  · intro t ht hne
    rw [indicator_of_notMem, mul_zero]
    intro hxt
    exact hne (eq_of_mem_activeSet hx ht hs₀ hxt hact)
  · intro h'; exact absurd hs₀ h'

/-- Off the tie set, the `x`-derivative of the area integrand is
`−Σ_t cos t · dIntegrand(t, x)` (translation in the `x` direction moves each support value by
`cos t`). -/
theorem l651_hasDerivAt_areaIntegrand (hx : x ∉ tieAllθ θ ω Θ h) :
    HasDerivAt (areaIntegrandθ θ ω Θ hP.nonempty h)
      (-∑ t ∈ diamondθFin θ ω Θ, cos t * dIntegrandθ θ ω Θ hP.nonempty h t x) x := by
  classical
  obtain ⟨sU, hsU, hU⟩ := selection_roofUθ (θ := θ) (ω := ω) (Θ := Θ) h x
  obtain ⟨sF, hsF, hF⟩ := selection_floorFθ (θ := θ) (ω := ω) (Θ := Θ) h x
  obtain ⟨sR, hsR, hR⟩ := selection_roofRθ hP h x
  have t0 := l651_not_mem_tieSet0 hx
  have t1 := l651_not_mem_tieSet1 hx
  have dU := hasDerivAt_of_selection (continuous_roofUθ h) (selection_roofUθ h) t0 hsU hU
  have dF := hasDerivAt_of_selection (continuous_floorFθ h) (selection_floorFθ (Θ := Θ) h) t1 hsF hF
  have dR := hasDerivAt_of_selection (continuous_roofRθ (θ := θ) hP.nonempty h)
    (selection_roofRθ hP h) t1 hsR hR
  have cU := l651_sum_cos_indicator t0 hsU hU
  have cF := l651_sum_cos_indicator t1 hsF hF
  have cR := l651_sum_cos_indicator t1 hsR hR
  have key : ∀ t, cos t * dIntegrandθ θ ω Θ hP.nonempty h t x =
      (posUθ θ ω Θ h).indicator (fun _ => (1 : ℝ)) x *
        (cos t * (activeSet (roofUθ θ ω Θ h) (famA0 h) famBs t).indicator
          (fun _ => (sin t)⁻¹) x) -
      (posUθ θ ω Θ h).indicator (fun _ => (1 : ℝ)) x *
        (cos t * (activeSet (floorFθ θ ω h) (famA1 h) famBs t).indicator
          (fun _ => (sin t)⁻¹) x) -
      ((posRθ θ ω Θ hP.nonempty h).indicator (fun _ => (1 : ℝ)) x *
        (cos t * (activeSet (roofRθ θ Θ hP.nonempty h) (famA1 h) famBs t).indicator
          (fun _ => (sin t)⁻¹) x) -
      (posRθ θ ω Θ hP.nonempty h).indicator (fun _ => (1 : ℝ)) x *
        (cos t * (activeSet (floorFθ θ ω h) (famA1 h) famBs t).indicator
          (fun _ => (sin t)⁻¹) x)) := by
    intro t
    simp only [dIntegrandθ, actU_eqθ, actF_eqθ, actR_eqθ, Set.indicator_apply]
    split_ifs <;> ring
  have hsum : ∑ t ∈ diamondθFin θ ω Θ, cos t * dIntegrandθ θ ω Θ hP.nonempty h t x =
      (posUθ θ ω Θ h).indicator (fun _ => -famBs sU + famBs sF) x -
      (posRθ θ ω Θ hP.nonempty h).indicator (fun _ => -famBs sR + famBs sF) x := by
    rw [Finset.sum_congr rfl fun t _ => key t]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, cU, cF, cR]
    simp only [Set.indicator_apply]
    split_ifs <;> ring
  rw [hsum]
  have h1 : HasDerivAt (fun x => max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0)
      ((posUθ θ ω Θ h).indicator (fun _ => famBs sU - famBs sF) x) x := by
    rcases lt_or_gt_of_ne (roofU_ne_floorFθ hx) with hlt | hlt
    · rw [indicator_of_notMem (show x ∉ posUθ θ ω Θ h from fun h' => (lt_asymm hlt) h')]
      exact hasDerivAt_max_zero_of_neg (dU.sub dF) (by simpa using hlt)
    · rw [indicator_of_mem (show x ∈ posUθ θ ω Θ h from hlt)]
      exact hasDerivAt_max_zero_of_pos (dU.sub dF) (by simpa using hlt)
  have h2 : HasDerivAt (fun x => max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0)
      ((posRθ θ ω Θ hP.nonempty h).indicator (fun _ => famBs sR - famBs sF) x) x := by
    rcases lt_or_gt_of_ne (roofR_ne_floorFθ hP hx) with hlt | hlt
    · rw [indicator_of_notMem (show x ∉ posRθ θ ω Θ hP.nonempty h from
        fun h' => (lt_asymm hlt) h')]
      exact hasDerivAt_max_zero_of_neg (dR.sub dF) (by simpa using hlt)
    · rw [indicator_of_mem (show x ∈ posRθ θ ω Θ hP.nonempty h from hlt)]
      exact hasDerivAt_max_zero_of_pos (dR.sub dF) (by simpa using hlt)
  refine (h1.sub h2).congr_deriv ?_
  simp only [Set.indicator_apply]
  split_ifs <;> ring

theorem l651_dIntegrand_eq_zero {t : ℝ} (hU : x ∉ posUθ θ ω Θ h)
    (hR : x ∉ posRθ θ ω Θ hP.nonempty h) : dIntegrandθ θ ω Θ hP.nonempty h t x = 0 := by
  simp only [dIntegrandθ, indicator_of_notMem hU, indicator_of_notMem hR, sub_zero]

theorem l651_integrable_dIntegrand (h : ℝ → ℝ) (t : ℝ) :
    Integrable (dIntegrandθ θ ω Θ hP.nonempty h t) := by
  obtain ⟨M, -, hM⟩ := exists_windowθ hP h
  have hM' := hM h (fun s _ => by simp)
  have hU := posU_subset_windowθ fun x hx => (hM' x hx).1
  have hR := posR_subset_windowθ hP fun x hx => (hM' x hx).2
  have hfin : ∀ {A B : Set ℝ}, B ⊆ Icc (-M) M → volume (A ∩ B) ≠ ⊤ := fun hB =>
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (inter_subset_right.trans hB))
  have hmU := (isOpen_posUθ (θ := θ) (ω := ω) (Θ := Θ) h).measurableSet
  have hmR := (isOpen_posRθ (θ := θ) (ω := ω) hP.nonempty h).measurableSet
  have hm1 := ((isClosed_actUθ (θ := θ) (ω := ω) (Θ := Θ) h t).measurableSet).inter hmU
  have hm2 := ((isClosed_actFθ (θ := θ) (ω := ω) h t).measurableSet).inter hmU
  have hm3 := ((isClosed_actRθ (θ := θ) hP.nonempty h t).measurableSet).inter hmR
  have hm4 := ((isClosed_actFθ (θ := θ) (ω := ω) h t).measurableSet).inter hmR
  have hi : ∀ {S : Set ℝ}, MeasurableSet S → volume S ≠ ⊤ →
      Integrable (S.indicator fun _ => (sin t)⁻¹) := fun hS hSf =>
    (integrableOn_const hSf).integrable_indicator hS
  rw [dIntegrand_eqθ hP]
  exact ((hi hm1 (hfin hU)).sub (hi hm2 (hfin hU))).sub ((hi hm3 (hfin hR)).sub (hi hm4 (hfin hR)))

/-- **Lemma 6.5.1**, second component, in graph form: `Σ_{t ∈ Θ⋄} (σ(t) − τ(t)) cos t = 0`. -/
theorem sum_sigmaH_sub_tauHθ_mul_cos (h : ℝ → ℝ) :
    ∑ t ∈ diamondθFin θ ω Θ, (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) * cos t = 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_windowθ hP h
  have hM' := hM h (fun s _ => by simp)
  set D : ℝ → ℝ := fun x => ∑ t ∈ diamondθFin θ ω Θ, cos t * dIntegrandθ θ ω Θ hP.nonempty h t x
    with hD
  have hDint : Integrable D :=
    integrable_finsetSum _ fun t _ => (l651_integrable_dIntegrand hP h t).const_mul (cos t)
  have hzero : ∀ x, M ≤ |x| → D x = 0 := by
    intro x hx
    have hUx : x ∉ posUθ θ ω Θ h := fun h' => (not_lt.2 (hM' x hx).1) h'
    have hRx : x ∉ posRθ θ ω Θ hP.nonempty h := fun h' => (not_lt.2 (hM' x hx).2) h'
    exact Finset.sum_eq_zero fun t _ => by rw [l651_dIntegrand_eq_zero hP hUx hRx, mul_zero]
  have hgM : areaIntegrandθ θ ω Θ hP.nonempty h M = 0 :=
    areaIntegrand_eq_zeroθ hP (hM' M (by rw [abs_of_pos hM0])).1
      (hM' M (by rw [abs_of_pos hM0])).2
  have hgm : areaIntegrandθ θ ω Θ hP.nonempty h (-M) = 0 :=
    areaIntegrand_eq_zeroθ hP (hM' (-M) (by rw [abs_neg, abs_of_pos hM0])).1
      (hM' (-M) (by rw [abs_neg, abs_of_pos hM0])).2
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
    (areaIntegrandθ θ ω Θ hP.nonempty h) (fun x => -D x) (by linarith : -M ≤ M)
    (tieAll_finiteθ hP h).countable (continuous_areaIntegrandθ hP.nonempty h).continuousOn
    (fun x hx => l651_hasDerivAt_areaIntegrand hP hx.2) hDint.neg.intervalIntegrable
  rw [hgM, hgm, sub_zero, intervalIntegral.integral_neg, neg_eq_zero] at hFTC
  have hwin : ∫ x in -M..M, D x = ∫ x, D x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hint : ∫ x, D x = ∑ t ∈ diamondθFin θ ω Θ,
      cos t * (sigmaHθ θ ω Θ h t - tauHθ θ ω Θ hP.nonempty h t) := by
    rw [hD, integral_finsetSum _ fun t _ => (l651_integrable_dIntegrand hP h t).const_mul (cos t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul, integral_dIntegrandθ hP h t]
  rw [hwin, hint] at hFTC
  rw [← hFTC]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end Graph

/-! ## Lemma 6.5.1 for polygon caps -/

section Cap

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- The defect is the graph quantity `σ − τ` on `Θ⋄` (Lemma 6.4.3). -/
theorem defectθ_eq_sigmaH_sub_tauH (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω Θ) :
    defectθ θ ω Θ K φ =
      sigmaHθ θ ω Θ (supportFn K) φ - tauHθ θ ω Θ hP.nonempty (supportFn K) φ := by
  rw [defectθ, edgeLength_eq_sigmaHθ hP hK hφ, tauθ_eq_tauHθ hP hK hφ]

/-- **Lemma 6.5.1**, first component: `Σ_{φ ∈ Θ⋄} d_K(φ) sin φ = 0`. -/
theorem sum_defectθ_mul_sin (hK : IsPolyCapθ θ ω Θ K) :
    ∑ φ ∈ diamondθFin θ ω Θ, defectθ θ ω Θ K φ * sin φ = 0 := by
  rw [Finset.sum_congr rfl fun φ hφ => by rw [defectθ_eq_sigmaH_sub_tauH hP hK hφ]]
  exact sum_sigmaH_sub_tauHθ hP (supportFn K)

/-- **Lemma 6.5.1**, second component: `Σ_{φ ∈ Θ⋄} d_K(φ) cos φ = 0`. -/
theorem sum_defectθ_mul_cos (hK : IsPolyCapθ θ ω Θ K) :
    ∑ φ ∈ diamondθFin θ ω Θ, defectθ θ ω Θ K φ * cos φ = 0 := by
  rw [Finset.sum_congr rfl fun φ hφ => by rw [defectθ_eq_sigmaH_sub_tauH hP hK hφ]]
  exact sum_sigmaH_sub_tauHθ_mul_cos hP (supportFn K)

/-- **Lemma 6.5.1**: `Σ_{φ ∈ Θ⋄} d_K(φ) v_φ = 0`. -/
theorem sum_defectθ_smul_v (hK : IsPolyCapθ θ ω Θ K) :
    ∑ φ ∈ diamondθFin θ ω Θ, defectθ θ ω Θ K φ • v φ = 0 := by
  have h1 := sum_defectθ_mul_sin hP hK
  have h2 := sum_defectθ_mul_cos hP hK
  ext i
  fin_cases i
  · simp [v, h1]
  · simp [v, h2]

/-- **Lemma 6.5.1**: `sin φ · |d_K(φ)| ≤ E_Θ(K)` at every normal `φ ∈ Θ⋄`. -/
theorem sin_mul_abs_defectθ_le (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    sin φ * |defectθ θ ω Θ K φ| ≤ totalDefectθ θ ω Θ K := by
  set d := defectθ θ ω Θ K
  have hsum := sum_defectθ_mul_sin hP hK
  have hsin : ∀ ψ ∈ diamondθFin θ ω Θ, 0 < sin ψ := fun ψ hψ => hP.sin_pos hψ
  -- positive and negative parts of the weighted sum have equal mass
  have hsplit : ∀ ψ, d ψ * sin ψ = max (d ψ) 0 * sin ψ - max (-d ψ) 0 * sin ψ := fun ψ => by
    rcases le_total 0 (d ψ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have heq : ∑ ψ ∈ diamondθFin θ ω Θ, max (d ψ) 0 * sin ψ =
      ∑ ψ ∈ diamondθFin θ ω Θ, max (-d ψ) 0 * sin ψ := by
    rw [Finset.sum_congr rfl fun ψ _ => hsplit ψ, Finset.sum_sub_distrib, sub_eq_zero] at hsum
    exact hsum
  have hP_le : ∑ ψ ∈ diamondθFin θ ω Θ, max (d ψ) 0 * sin ψ ≤ totalDefectθ θ ω Θ K := by
    refine Finset.sum_le_sum fun ψ _ => ?_
    have := sin_le_one ψ
    nlinarith [le_max_right (d ψ) 0]
  rcases le_total 0 (d φ) with h | h
  · rw [abs_of_nonneg h]
    have : d φ * sin φ ≤ ∑ ψ ∈ diamondθFin θ ω Θ, max (d ψ) 0 * sin ψ := by
      have := Finset.single_le_sum (f := fun ψ => max (d ψ) 0 * sin ψ)
        (fun ψ hψ => mul_nonneg (le_max_right _ _) (hsin ψ hψ).le) hφ
      simpa [max_eq_left h] using this
    linarith
  · rw [abs_of_nonpos h]
    have : -d φ * sin φ ≤ ∑ ψ ∈ diamondθFin θ ω Θ, max (-d ψ) 0 * sin ψ := by
      have := Finset.single_le_sum (f := fun ψ => max (-d ψ) 0 * sin ψ)
        (fun ψ hψ => mul_nonneg (le_max_right _ _) (hsin ψ hψ).le) hφ
      simpa [max_eq_left (neg_nonneg.2 h)] using this
    linarith

/-- **Lemma 6.5.1**, last sentence: an unbalanced polygon cap has a positive defect at some
normal. -/
theorem exists_defectθ_pos (hK : IsPolyCapθ θ ω Θ K) (hnb : ¬ IsBalancedθ θ ω Θ K) :
    ∃ φ ∈ diamondθFin θ ω Θ, 0 < defectθ θ ω Θ K φ := by
  by_contra hcon
  push Not at hcon
  apply hnb
  intro φ hφ
  have hsum := sum_defectθ_mul_sin hP hK
  have hnonpos : ∀ ψ ∈ diamondθFin θ ω Θ, defectθ θ ω Θ K ψ * sin ψ ≤ 0 := fun ψ hψ =>
    mul_nonpos_of_nonpos_of_nonneg (hcon ψ hψ) (hP.sin_pos hψ).le
  have := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hsum φ hφ
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [defectθ, sub_eq_zero] at h1; exact h1
  · exact absurd h1 (hP.sin_pos hφ).ne'

/-- **Lemma 6.5.1**, as printed: for a polygon cap `K` with angle set `Θ`,
`Σ_{φ ∈ Θ⋄} d_K(φ) v_φ = 0` and `sin φ |d_K(φ)| ≤ E_Θ(K)` at every normal `φ ∈ Θ⋄`; in
particular an unbalanced cap has a positive defect at some normal. -/
theorem lemma651 (hK : IsPolyCapθ θ ω Θ K) :
    ∑ φ ∈ diamondθFin θ ω Θ, defectθ θ ω Θ K φ • v φ = 0 ∧
    (∀ φ ∈ diamondθFin θ ω Θ, sin φ * |defectθ θ ω Θ K φ| ≤ totalDefectθ θ ω Θ K) ∧
    (¬ IsBalancedθ θ ω Θ K → ∃ φ ∈ diamondθFin θ ω Θ, 0 < defectθ θ ω Θ K φ) :=
  ⟨sum_defectθ_smul_v hP hK, fun _ hφ => sin_mul_abs_defectθ_le hP hK hφ,
    exists_defectθ_pos hP hK⟩

end Cap

end AngledSofa.Paper
