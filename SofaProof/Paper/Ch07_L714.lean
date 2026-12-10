import SofaProof.Paper.Ch02_C233
import SofaProof.Paper.Ch07_L711
import SofaProof.Obtuse.PatternI.C2076ArmsCore
import SofaProof.Acute.ArmConv

/-!
# Lemma 7.1.4 (Arm-length derivatives), as printed

**Lemma 7.1.4.** With the one-sided derivatives of the support data,

  `f^± = (b − c a)/s − a'_±`,   `g^± = b'_± + (a − c b)/s`.

The right-continuous functions `f⁺`, `g⁺` have bounded variation. As measures on `(0, ω]`,

  `df⁺ = (g⁺ + c f⁺)/s dt − σ^α_K`,   `dg⁺ = −(f⁺ + c g⁺)/s dt + σ^β_K`,

where `σ^γ_K(A) = σ_K(γ(A))` for `γ = α, β`.

Here `a(t) = h_K(α(t))`, `b(t) = h_K(β(t))`, `c = cos θ`, `s = sin θ`; `a'_+`, `a'_-` are the
right and left derivatives (`derivWithin` on `[t, ∞)` and `(−∞, t]`), and `f^±`, `g^±` are
`armFp`, `armFm`, `armGp`, `armGm`. Since `γ((u, x]) = (γ(u), γ(x)]`, the identity of measures is
stated on the intervals `(u, x]`, which determine a finite signed measure:
`f⁺(x) − f⁺(u) = ∫_u^x (g⁺ + c f⁺)/s − σ_K((α(u), α(x)])` (`lem714_df`), and in terms of the
Lebesgue–Stieltjes measure of `f⁺` on `(a, b]` (`lem714_df_lsIntegral`, with `Paper.lsIntegral`
of `Ch02ProductRule.lean`, as in Corollary 2.3.3).

Everything holds for every compact nonempty `K` and every `θ` with `sin θ ≠ 0` (in particular
`0 < θ < π`, the range of Section 7.1), on every interval of times. This contains the printed
range `(0, ω]`.

## Proof (as printed)

The corner has tangential coordinates `y · v_α = (b − c a)/s` and `y · v_β = (c b − a)/s`
(Lemma 2.4.2), and the contacts have `c^±_γ · v_γ = (h_K)'_±(γ)` (Corollary 2.3.3). This gives the
identities. For the measures, `f⁺ = y · v_α − e⁺_K(α)`, where `y · v_α` is Lipschitz with right
derivative `(b'_+ − c a'_+)/s` and `d e⁺_K = σ_K − h_K dφ` (Corollary 2.3.3). Substituting the
identities and `s² + c² = 1` gives the integrand `(g⁺ + c f⁺)/s`. Bounded variation follows from
the measure identity.

## Main statements

* `lem714_f_right`, `lem714_f_left`, `lem714_g_right`, `lem714_g_left`: the identities.
* `lem714_df`, `lem714_dg`: the measure identities on intervals.
* `lem714_boundedVariationOn_f`, `lem714_boundedVariationOn_g`, `lem714_rightContOn_f`,
  `lem714_rightContOn_g`: bounded variation and right-continuity.
* `lem714_df_lsIntegral`, `lem714_dg_lsIntegral`: the measure identities for the
  Lebesgue–Stieltjes measures.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The identities -/

/-- **Lemma 7.1.4**: `f⁺ = (b − c a)/s − a'_+`. -/
theorem lem714_f_right (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (t : ℝ) :
    armFp θ K t = (supportFn K (be t) - cos θ * supportFn K (al θ t)) / sin θ -
      derivWithin (fun r => supportFn K (al θ r)) (Ici t) t := by
  have hd := (lem711_right_supp hK hne (π / 2 - θ) t).derivWithin (uniqueDiffWithinAt_Ici t)
  change derivWithin (fun r => supportFn K (al θ r)) (Ici t) t = _ at hd
  rw [hd]
  change _ = _ - ⟪vtxP K (al θ t), v (al θ t)⟫
  rw [Acute.armFp, inner_sub_left, inner_outerC_v_al hs]; ring

/-- **Lemma 7.1.4**: `f⁻ = (b − c a)/s − a'_-`. -/
theorem lem714_f_left (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (t : ℝ) :
    armFm θ K t = (supportFn K (be t) - cos θ * supportFn K (al θ t)) / sin θ -
      derivWithin (fun r => supportFn K (al θ r)) (Iic t) t := by
  have hd := (lem711_left_supp hK hne (π / 2 - θ) t).derivWithin (uniqueDiffWithinAt_Iic t)
  change derivWithin (fun r => supportFn K (al θ r)) (Iic t) t = _ at hd
  rw [hd]
  change _ = _ - ⟪vtxM K (al θ t), v (al θ t)⟫
  rw [Acute.armFm, inner_sub_left, inner_outerC_v_al hs]; ring

/-- **Lemma 7.1.4**: `g⁺ = b'_+ + (a − c b)/s`. -/
theorem lem714_g_right (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (t : ℝ) :
    armGp θ K t = derivWithin (fun r => supportFn K (be r)) (Ici t) t +
      (supportFn K (al θ t) - cos θ * supportFn K (be t)) / sin θ := by
  have hd := (lem711_right_supp hK hne (π / 2) t).derivWithin (uniqueDiffWithinAt_Ici t)
  change derivWithin (fun r => supportFn K (be r)) (Ici t) t = _ at hd
  rw [hd]
  change _ = ⟪vtxP K (be t), v (be t)⟫ + _
  rw [Acute.armGp, inner_sub_left, inner_outerC_v_be hs]; ring

/-- **Lemma 7.1.4**: `g⁻ = b'_- + (a − c b)/s`. -/
theorem lem714_g_left (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (t : ℝ) :
    armGm θ K t = derivWithin (fun r => supportFn K (be r)) (Iic t) t +
      (supportFn K (al θ t) - cos θ * supportFn K (be t)) / sin θ := by
  have hd := (lem711_left_supp hK hne (π / 2) t).derivWithin (uniqueDiffWithinAt_Iic t)
  change derivWithin (fun r => supportFn K (be r)) (Iic t) t = _ at hd
  rw [hd]
  change _ = ⟪vtxM K (be t), v (be t)⟫ + _
  rw [Acute.armGm, inner_sub_left, inner_outerC_v_be hs]; ring

/-! ## The measure identities -/

theorem lem714_armFp_eq (hs : sin θ ≠ 0) (t : ℝ) :
    armFp θ K t = (supportFn K (be t) - supportFn K (al θ t) * cos θ) / sin θ -
      edgeMax K (al θ t) := by
  rw [Acute.armFp_eq, inner_outerC_v_al hs]

theorem lem714_armGp_eq (hs : sin θ ≠ 0) (t : ℝ) :
    armGp θ K t = edgeMax K (be t) -
      (supportFn K (be t) * cos θ - supportFn K (al θ t)) / sin θ := by
  rw [Acute.armGp_eq, inner_outerC_v_be hs]

/-- The integrand of `df⁺` in terms of the support data. -/
theorem lem714_integrand_f (hs : sin θ ≠ 0) (t : ℝ) :
    (armGp θ K t + cos θ * armFp θ K t) / sin θ =
      (edgeMax K (t + π / 2) - cos θ * edgeMax K (t + (π / 2 - θ))) / sin θ +
        supportFn K (t + (π / 2 - θ)) := by
  rw [lem714_armFp_eq hs, lem714_armGp_eq hs]
  change (edgeMax K (t + π / 2) - (supportFn K (t + π / 2) * cos θ -
      supportFn K (t + (π / 2 - θ))) / sin θ + cos θ * ((supportFn K (t + π / 2) -
      supportFn K (t + (π / 2 - θ)) * cos θ) / sin θ - edgeMax K (t + (π / 2 - θ)))) / sin θ = _
  have h1 : sin θ ^ 2 = 1 - cos θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
  generalize supportFn K (t + (π / 2 - θ)) = A
  generalize supportFn K (t + π / 2) = B
  generalize edgeMax K (t + (π / 2 - θ)) = EA
  generalize edgeMax K (t + π / 2) = EB
  field_simp
  linear_combination (-A) * h1

/-- The integrand of `dg⁺` in terms of the support data. -/
theorem lem714_integrand_g (hs : sin θ ≠ 0) (t : ℝ) :
    (armFp θ K t + cos θ * armGp θ K t) / sin θ =
      (cos θ * edgeMax K (t + π / 2) - edgeMax K (t + (π / 2 - θ))) / sin θ +
        supportFn K (t + π / 2) := by
  rw [lem714_armFp_eq hs, lem714_armGp_eq hs]
  change ((supportFn K (t + π / 2) - supportFn K (t + (π / 2 - θ)) * cos θ) / sin θ -
      edgeMax K (t + (π / 2 - θ)) + cos θ * (edgeMax K (t + π / 2) -
      (supportFn K (t + π / 2) * cos θ - supportFn K (t + (π / 2 - θ))) / sin θ)) / sin θ = _
  have h1 : sin θ ^ 2 = 1 - cos θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
  generalize supportFn K (t + (π / 2 - θ)) = A
  generalize supportFn K (t + π / 2) = B
  generalize edgeMax K (t + (π / 2 - θ)) = EA
  generalize edgeMax K (t + π / 2) = EB
  field_simp
  linear_combination (-B) * h1

open AngledSofa.Obtuse.PatternI.C2076.Arms in
/-- `∫_u^x` of the `df⁺` integrand. -/
theorem lem714_integral_f (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (u x : ℝ) :
    ∫ t in u..x, (armGp θ K t + cos θ * armFp θ K t) / sin θ =
      ((supportFn K (be x) - supportFn K (be u)) -
        cos θ * (supportFn K (al θ x) - supportFn K (al θ u))) / sin θ +
      ∫ t in u..x, supportFn K (t + (π / 2 - θ)) := by
  simp_rw [lem714_integrand_f hs]
  have hB := intervalIntegrable_edgeMax_comp hK hne (π / 2) u x
  have hA := intervalIntegrable_edgeMax_comp hK hne (π / 2 - θ) u x
  rw [intervalIntegral.integral_add ((hB.sub (hA.const_mul _)).div_const _)
      (intervalIntegrable_supportFn_comp hK hne _ u x),
    intervalIntegral.integral_div, intervalIntegral.integral_sub hB (hA.const_mul _),
    intervalIntegral.integral_const_mul, integral_edgeMax_comp hK hne, integral_edgeMax_comp hK hne]
  rfl

open AngledSofa.Obtuse.PatternI.C2076.Arms in
/-- `∫_u^x` of the `dg⁺` integrand. -/
theorem lem714_integral_g (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (u x : ℝ) :
    ∫ t in u..x, (armFp θ K t + cos θ * armGp θ K t) / sin θ =
      (cos θ * (supportFn K (be x) - supportFn K (be u)) -
        (supportFn K (al θ x) - supportFn K (al θ u))) / sin θ +
      ∫ t in u..x, supportFn K (t + π / 2) := by
  simp_rw [lem714_integrand_g hs]
  have hB := intervalIntegrable_edgeMax_comp hK hne (π / 2) u x
  have hA := intervalIntegrable_edgeMax_comp hK hne (π / 2 - θ) u x
  rw [intervalIntegral.integral_add (((hB.const_mul _).sub hA).div_const _)
      (intervalIntegrable_supportFn_comp hK hne _ u x),
    intervalIntegral.integral_div, intervalIntegral.integral_sub (hB.const_mul _) hA,
    intervalIntegral.integral_const_mul, integral_edgeMax_comp hK hne, integral_edgeMax_comp hK hne]
  rfl

open AngledSofa.Obtuse.PatternI.C2076.Arms in
/-- **Lemma 7.1.4**, `df⁺ = (g⁺ + c f⁺)/s dt − σ^α_K` on every interval `(u, x]`:
`f⁺(x) − f⁺(u) = ∫_u^x (g⁺ + c f⁺)/s − σ_K((α(u), α(x)])`. -/
theorem lem714_df (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) {u x : ℝ}
    (hux : u ≤ x) :
    armFp θ K x - armFp θ K u =
      (∫ t in u..x, (armGp θ K t + cos θ * armFp θ K t) / sin θ) -
        (sigmaK K (Ioc (al θ u) (al θ x))).toReal := by
  have hI : ∫ s in al θ u..al θ x, supportFn K s =
      ∫ t in u..x, supportFn K (t + (π / 2 - θ)) :=
    (intervalIntegral.integral_comp_add_right (fun s => supportFn K s) (π / 2 - θ)).symm
  rw [lem714_integral_f hK hne hs, sigmaK_Ioc_toReal' hK hne (by simp only [al]; linarith),
    lem714_armFp_eq hs, lem714_armFp_eq hs, hI]
  ring

open AngledSofa.Obtuse.PatternI.C2076.Arms in
/-- **Lemma 7.1.4**, `dg⁺ = −(f⁺ + c g⁺)/s dt + σ^β_K` on every interval `(u, x]`:
`g⁺(x) − g⁺(u) = −∫_u^x (f⁺ + c g⁺)/s + σ_K((β(u), β(x)])`. -/
theorem lem714_dg (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) {u x : ℝ}
    (hux : u ≤ x) :
    armGp θ K x - armGp θ K u =
      -(∫ t in u..x, (armFp θ K t + cos θ * armGp θ K t) / sin θ) +
        (sigmaK K (Ioc (be u) (be x))).toReal := by
  have hI : ∫ s in be u..be x, supportFn K s = ∫ t in u..x, supportFn K (t + π / 2) :=
    (intervalIntegral.integral_comp_add_right (fun s => supportFn K s) (π / 2)).symm
  rw [lem714_integral_g hK hne hs, sigmaK_Ioc_toReal' hK hne (by simp only [be]; linarith),
    lem714_armGp_eq hs, lem714_armGp_eq hs, hI]
  ring

/-! ## Bounded variation and right-continuity -/

/-- **Lemma 7.1.4**: `f⁺` is right-continuous. -/
theorem lem714_rightCont_f (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    ContinuousWithinAt (armFp θ K) (Ici t) t := by
  have hal : ContinuousWithinAt (al θ) (Ici t) t :=
    (continuous_add_const (π / 2 - θ)).continuousWithinAt
  have hmap : MapsTo (al θ) (Ici t) (Ici (al θ t)) := fun s hs' => by
    simp only [al, mem_Ici] at hs' ⊢; linarith
  have hv : ContinuousWithinAt (fun r => vtxP K (al θ r)) (Ici t) t :=
    (continuousWithinAt_vtxP hK hne (al θ t)).comp hal hmap
  have hva : Continuous fun r => v (al θ r) := continuous_v.comp (by unfold al; fun_prop)
  exact (((SideLimit.continuous_outerC' hK hne θ).continuousWithinAt).sub hv).inner
    hva.continuousWithinAt

/-- **Lemma 7.1.4**: `g⁺` is right-continuous. -/
theorem lem714_rightCont_g (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    ContinuousWithinAt (armGp θ K) (Ici t) t := by
  have hbe : ContinuousWithinAt be (Ici t) t :=
    (continuous_add_const (π / 2)).continuousWithinAt
  have hmap : MapsTo be (Ici t) (Ici (be t)) := fun s hs' => by
    simp only [be, mem_Ici] at hs' ⊢; linarith
  have hv : ContinuousWithinAt (fun r => vtxP K (be r)) (Ici t) t :=
    (continuousWithinAt_vtxP hK hne (be t)).comp hbe hmap
  have hvb : Continuous fun r => v (be r) := continuous_v.comp (by unfold be; fun_prop)
  exact (hv.sub (SideLimit.continuous_outerC' hK hne θ).continuousWithinAt).inner
    hvb.continuousWithinAt

theorem lem714_rightContOn_f (hK : IsCompact K) (hne : K.Nonempty) (a b : ℝ) :
    RightContOn (armFp θ K) a b := fun t _ => lem714_rightCont_f hK hne t

theorem lem714_rightContOn_g (hK : IsCompact K) (hne : K.Nonempty) (a b : ℝ) :
    RightContOn (armGp θ K) a b := fun t _ => lem714_rightCont_g hK hne t

/-- A bound for the integrands: `|(E_β − c E_α)/s + h|`, `|(c E_β − E_α)/s + h| ≤ C`. -/
theorem lem714_integrand_bound (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (e c d : ℝ) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (φ ψ χ : ℝ) :
    |(c * edgeMax K φ - d * edgeMax K ψ) / e + supportFn K χ| ≤ 2 * R / |e| + R := by
  have h1 := abs_edgeMax_le hK hne hR φ
  have h2 := abs_edgeMax_le hK hne hR ψ
  have h3 := abs_supportFn_le hK hne hR χ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans h3
  have hnum : |c * edgeMax K φ - d * edgeMax K ψ| ≤ 2 * R := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg d, abs_nonneg (edgeMax K φ), abs_nonneg (edgeMax K ψ)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div]
  rcases eq_or_ne e 0 with he | he
  · simp [he]; linarith
  · have : |c * edgeMax K φ - d * edgeMax K ψ| / |e| ≤ 2 * R / |e| :=
      div_le_div_of_nonneg_right hnum (abs_nonneg e)
    linarith

/-- **Lemma 7.1.4**: `f⁺` has bounded variation on every `[a, b]`. -/
theorem lem714_boundedVariationOn_f (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (a b : ℝ) : BoundedVariationOn (armFp θ K) (Icc a b) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK hne
  set C := 2 * R / |sin θ| + R
  have hmono : MonotoneOn (fun t => C * t + arcFn K (al θ t)) (Icc a b) := by
    intro x _ y _ hxy
    have h1 := arcFn_mono hK hne (show al θ x ≤ al θ y by simp only [al]; linarith)
    have : 0 ≤ C := by positivity
    simp only; nlinarith
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_of_dist_le hmono ?_)
  intro x _ y _ hxy
  rw [Real.dist_eq, lem714_df hK hne hs hxy,
    sigmaK_Ioc_toReal hK hne (by simp only [al]; linarith)]
  have hint : |∫ t in x..y, (armGp θ K t + cos θ * armFp θ K t) / sin θ| ≤ C * (y - x) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := C)
      (f := fun t => (armGp θ K t + cos θ * armFp θ K t) / sin θ) (fun t _ => by
        rw [Real.norm_eq_abs, lem714_integrand_f hs, ← one_mul (edgeMax K (t + π / 2))]
        exact lem714_integrand_bound hK hne hR _ _ _ (by simp) (abs_cos_le_one θ) _ _ _)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at this
  have harc := arcFn_mono hK hne (show al θ x ≤ al θ y by simp only [al]; linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.2 harc)]
  linarith

/-- **Lemma 7.1.4**: `g⁺` has bounded variation on every `[a, b]`. -/
theorem lem714_boundedVariationOn_g (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (a b : ℝ) : BoundedVariationOn (armGp θ K) (Icc a b) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hK hne
  set C := 2 * R / |sin θ| + R
  have hmono : MonotoneOn (fun t => C * t + arcFn K (be t)) (Icc a b) := by
    intro x _ y _ hxy
    have h1 := arcFn_mono hK hne (show be x ≤ be y by simp only [be]; linarith)
    have : 0 ≤ C := by positivity
    simp only; nlinarith
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_of_dist_le hmono ?_)
  intro x _ y _ hxy
  rw [Real.dist_eq, lem714_dg hK hne hs hxy,
    sigmaK_Ioc_toReal hK hne (by simp only [be]; linarith)]
  have hint : |∫ t in x..y, (armFp θ K t + cos θ * armGp θ K t) / sin θ| ≤ C * (y - x) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := C)
      (f := fun t => (armFp θ K t + cos θ * armGp θ K t) / sin θ) (fun t _ => by
        rw [Real.norm_eq_abs, lem714_integrand_g hs, ← one_mul (edgeMax K (t + (π / 2 - θ)))]
        exact lem714_integrand_bound hK hne hR _ _ _ (abs_cos_le_one θ) (by simp) _ _ _)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at this
  have harc := arcFn_mono hK hne (show be x ≤ be y by simp only [be]; linarith)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (sub_nonneg.2 harc)]
  linarith

/-! ## The Lebesgue–Stieltjes measures -/

/-- **Lemma 7.1.4**, as measures: the Lebesgue–Stieltjes measure `df⁺` on `(a, b]` gives every
`(u, x] ⊆ (a, b]` the mass `∫_u^x (g⁺ + c f⁺)/s − σ^α_K((u, x])`, with
`σ^α_K((u, x]) = σ_K((α(u), α(x)])`. -/
theorem lem714_df_lsIntegral (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) {a b : ℝ}
    (hab : a ≤ b) {u x : ℝ} (hau : a ≤ u) (hux : u ≤ x) (hxb : x ≤ b) :
    lsIntegral hab (lem714_boundedVariationOn_f hK hne hs a b) (lem714_rightContOn_f hK hne a b)
        ((Ioc u x).indicator 1) =
      (∫ t in u..x, (armGp θ K t + cos θ * armFp θ K t) / sin θ) -
        (sigmaK K (Ioc (al θ u) (al θ x))).toReal := by
  rw [lsIntegral_indicator_Ioc hab _ _ hau hux hxb]
  exact lem714_df hK hne hs hux

/-- **Lemma 7.1.4**, as measures: the Lebesgue–Stieltjes measure `dg⁺` on `(a, b]` gives every
`(u, x] ⊆ (a, b]` the mass `−∫_u^x (f⁺ + c g⁺)/s + σ^β_K((u, x])`, with
`σ^β_K((u, x]) = σ_K((β(u), β(x)])`. -/
theorem lem714_dg_lsIntegral (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) {a b : ℝ}
    (hab : a ≤ b) {u x : ℝ} (hau : a ≤ u) (hux : u ≤ x) (hxb : x ≤ b) :
    lsIntegral hab (lem714_boundedVariationOn_g hK hne hs a b) (lem714_rightContOn_g hK hne a b)
        ((Ioc u x).indicator 1) =
      -(∫ t in u..x, (armFp θ K t + cos θ * armGp θ K t) / sin θ) +
        (sigmaK K (Ioc (be u) (be x))).toReal := by
  rw [lsIntegral_indicator_Ioc hab _ _ hau hux hxb]
  exact lem714_dg hK hne hs hux

/-- `γ((u, x]) = (γ(u), γ(x)]` for `γ = α`. -/
theorem lem714_image_al_Ioc (θ u x : ℝ) : al θ '' Ioc u x = Ioc (al θ u) (al θ x) := by
  have : al θ = fun t => t + (π / 2 - θ) := rfl
  rw [this, image_add_const_Ioc]

/-- `γ((u, x]) = (γ(u), γ(x)]` for `γ = β`. -/
theorem lem714_image_be_Ioc (u x : ℝ) : be '' Ioc u x = Ioc (be u) (be x) := by
  have : be = fun t => t + π / 2 := rfl
  rw [this, image_add_const_Ioc]

end AngledSofa.Paper
