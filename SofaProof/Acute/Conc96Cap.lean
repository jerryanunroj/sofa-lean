import SofaProof.Acute.Conc96Core
import Sofa.QMax

/-!
# The cap term of `Q_θ`: area along Minkowski segments, and where `σ_K` lives

* **Where `σ_K` lives** (used in the proof of Proposition 9.6.5: "the only other possible mass
  is on the fixed floor"). For a `θ`-cap `K` (`0 < θ ≤ π/2`), sliding a contact point of the
  wall `β(θ)` (resp. `α(0)`) down that wall stays in `K` (it only lowers every support with
  normal in `J`), so the two lower corners of `K` lie in `K`. Between two normals whose support
  lines meet at a point of `K`, `h_K` is the support function of that point, so `σ_K` vanishes
  on `(β(θ), 3π/2)` and on `(−π/2, α(0))` (`sigmaK_Ioo_be_three_pi_div_two`,
  `sigmaK_Ioo_neg_pi_div_two_al`). Hence `∫_{(−π/2, 3π/2]} f dσ_K = ∫_J f dσ_K` whenever
  `f(3π/2) = 0` (`setIntegral_cap_eq`).
* **The area along Minkowski segments** (Lemma 8.3.2 and Lemma 9.1.2; the first term of
  Proposition 9.6.1): `|K_λ| = (1−λ)²|A| + λ(1−λ) V₂(A, B) + λ²|B|` with
  `V₂(A, B) = ∫ (h_A h_B − h_A' h_B')` over a full turn (`volumeReal_mix_expand`), and
  `V₂(A, B) − 2|A| = ∫_{S¹} (h_B − h_A) dσ_A` (`volB_sub_two_mul_volumeReal`), by the mixed
  closed form `Sofa.integral_Ioc_supportFn_sigmaK`.
-/

noncomputable section

namespace AngledSofa.Acute.Conc96

open Real Set Sofa MeasureTheory Filter
open scoped RealInnerProductSpace Interval Topology

variable {θ : ℝ} {K A B : Set ℝ²}

/-! ## Support functions on a wedge -/

theorem inner_v_u' (x y : ℝ) : ⟪v x, u y⟫ = sin (y - x) := by
  rw [inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one, sin_sub]; ring

theorem sin_mul_inner_u (y : ℝ²) (a b t : ℝ) :
    sin (b - a) * ⟪y, u t⟫ = sin (b - t) * ⟪y, u a⟫ + sin (t - a) * ⟪y, u b⟫ := by
  simp only [inner_eq, u_coord_zero, u_coord_one, sin_sub]; ring

/-- If the support lines with normals `a < b < a + π` meet at a point `p ∈ K`, then
`h_K = ⟪p, u_·⟫` on `[a, b]`. -/
theorem supportFn_eq_of_wedge (hK : IsCompact K) (hne : K.Nonempty) {p : ℝ²} (hp : p ∈ K)
    {a b : ℝ} (hab : a < b) (hba : b - a < π) (ha : ⟪p, u a⟫ = supportFn K a)
    (hb : ⟪p, u b⟫ = supportFn K b) {t : ℝ} (ht : t ∈ Icc a b) :
    supportFn K t = ⟪p, u t⟫ := by
  refine le_antisymm ?_ (le_supportFn hK hp t)
  rw [supportFn_le_iff hK hne]
  intro x hx
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hba
  have h1 : 0 ≤ sin (b - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have h2 : 0 ≤ sin (t - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have xa := le_supportFn hK hx a
  have xb := le_supportFn hK hx b
  have e1 := sin_mul_inner_u x a b t
  have e2 := sin_mul_inner_u p a b t
  have : sin (b - a) * ⟪x, u t⟫ ≤ sin (b - a) * ⟪p, u t⟫ := by
    rw [e1, e2, ha, hb]
    nlinarith [mul_le_mul_of_nonneg_left xa h1, mul_le_mul_of_nonneg_left xb h2]
  exact le_of_mul_le_mul_left this hs

/-- Under the hypotheses of `supportFn_eq_of_wedge`, `σ_K((a, b)) = 0`. -/
theorem sigmaK_Ioo_eq_zero_of_wedge (hK : IsCompact K) (hne : K.Nonempty) {p : ℝ²} (hp : p ∈ K)
    {a b : ℝ} (hab : a < b) (hba : b - a < π) (ha : ⟪p, u a⟫ = supportFn K a)
    (hb : ⟪p, u b⟫ = supportFn K b) : sigmaK K (Ioo a b) = 0 := by
  have hw := fun t (ht : t ∈ Icc a b) => supportFn_eq_of_wedge hK hne hp hab hba ha hb ht
  rw [sigmaK_eq hK hne]
  refine Sofa.StieltjesFunction.measure_Ioo_eq_zero_of_const _ hab
    (c := (∫ s in (0:ℝ)..a, supportFn K s) + ⟪p, v a⟫) fun t ht => ?_
  simp only [arcSF_apply]
  have harc : arcFn K t = edgeMax K t + ∫ s in (0:ℝ)..t, supportFn K s := by
    have := edgeMax_eq_arcFn_sub K t; linarith
  have hev : supportFn K =ᶠ[𝓝 t] fun s => ⟪p, u s⟫ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hw s (Ioo_subset_Icc_self hs)
  have hd : HasDerivAt (supportFn K) ⟪p, v t⟫ t :=
    (hasDerivAt_inner_u p t).congr_of_eventuallyEq hev
  have hedge : edgeMax K t = ⟪p, v t⟫ :=
    (uniqueDiffWithinAt_Ioi t).eq_deriv _ (hasDerivWithinAt_supportFn_Ioi hK hne t)
      hd.hasDerivWithinAt
  have hint : ∫ s in a..t, supportFn K s = ⟪p, v a⟫ - ⟪p, v t⟫ := by
    rw [← integral_inner_u p a t]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1.le] at hs
    exact hw s ⟨hs.1, hs.2.trans ht.2.le⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (integrable_supportFn hK hne 0 a) (integrable_supportFn hK hne a t)
  rw [harc, hedge, ← hsplit, hint]
  ring

/-! ## The two lower corners of a `θ`-cap -/

section Corners

variable (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K)
include hθ0 hθ1 hK

omit hθ0 hθ1 in
theorem capθ_coord_one_nonneg {p : ℝ²} (hp : p ∈ K) : 0 ≤ p 1 := by
  have h := le_supportFn hK.isCompact hp (3 * π / 2)
  rw [hK.supp_floor, inner_u_three_pi_div_two] at h
  linarith

/-- A point of `ℝ²` lies in `K` if it satisfies the supports with normals in `J` and lies on or
above the floor. -/
theorem capθ_mem_of {x : ℝ²} (hJ : ∀ φ ∈ Icc (al θ 0) (be θ), ⟪x, u φ⟫ ≤ supportFn K φ)
    (hx1 : 0 ≤ x 1) : x ∈ K := by
  have hS : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  rw [hK.eq_iInter]
  refine mem_iInter₂.2 fun φ hφ => ?_
  show ⟪x, u φ⟫ ≤ supportFn K φ
  rcases hφ with hφ | hφ
  · exact hJ φ (capJ_subset_Icc hS hφ)
  · have h3 : φ = 3 * π / 2 := by
      rcases hφ with h | h
      · rw [h, al_self]; ring
      · exact h
    rw [h3, hK.supp_floor, inner_u_three_pi_div_two]
    linarith

/-- The lower left corner of a `θ`-cap: the foot of the wall `β(θ)` on the floor lies in `K`. -/
theorem capθ_exists_cornerL :
    ∃ p ∈ K, ⟪p, u (be θ)⟫ = supportFn K (be θ) ∧ p 1 = 0 := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  set p0 := vtxP K (be θ)
  have hp0 : p0 ∈ K := vtxP_mem hKc hne _
  have hp01 := capθ_coord_one_nonneg hK hp0
  set μ := p0 1 / sin θ
  have hμ : 0 ≤ μ := div_nonneg hp01 hs.le
  refine ⟨p0 + μ • v (be θ), ?_, ?_, ?_⟩
  · refine capθ_mem_of hθ0 hθ1 hK (fun φ hφ => ?_) ?_
    · rw [inner_add_left, inner_smul_left, inner_v_u', RCLike.conj_to_real]
      have hsn : sin (φ - be θ) ≤ 0 := by
        apply sin_nonpos_of_nonpos_of_neg_pi_le
        · linarith [hφ.2]
        · have := hφ.1; simp only [al, be] at this ⊢; linarith
      nlinarith [le_supportFn hKc hp0 φ, mul_nonneg hμ (neg_nonneg.2 hsn)]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_be_one, μ]
      field_simp
      linarith
  · rw [inner_add_left, inner_smul_left, inner_v_u', sub_self, sin_zero, mul_zero, add_zero,
      inner_vtxP_u]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_be_one, μ]
    field_simp
    ring

/-- The lower right corner of a `θ`-cap: the foot of the wall `α(0)` on the floor lies in `K`. -/
theorem capθ_exists_cornerR :
    ∃ p ∈ K, ⟪p, u (al θ 0)⟫ = supportFn K (al θ 0) ∧ p 1 = 0 := by
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  set p0 := vtxP K (al θ 0)
  have hp0 : p0 ∈ K := vtxP_mem hKc hne _
  have hp01 := capθ_coord_one_nonneg hK hp0
  set μ := p0 1 / sin θ
  have hμ : 0 ≤ μ := div_nonneg hp01 hs.le
  refine ⟨p0 - μ • v (al θ 0), ?_, ?_, ?_⟩
  · refine capθ_mem_of hθ0 hθ1 hK (fun φ hφ => ?_) ?_
    · rw [inner_sub_left, inner_smul_left, inner_v_u', RCLike.conj_to_real]
      have hsn : 0 ≤ sin (φ - al θ 0) := by
        apply sin_nonneg_of_nonneg_of_le_pi
        · linarith [hφ.1]
        · have := hφ.2; simp only [al, be] at this ⊢; linarith
      nlinarith [le_supportFn hKc hp0 φ, mul_nonneg hμ hsn]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_al_one, sub_zero, μ]
      field_simp
      linarith
  · rw [inner_sub_left, inner_smul_left, inner_v_u', sub_self, sin_zero, mul_zero, sub_zero,
      inner_vtxP_u]
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_al_one, sub_zero, μ]
    field_simp
    ring

/-- `σ_K((β(θ), 3π/2)) = 0` for a `θ`-cap. -/
theorem sigmaK_Ioo_be_three_pi_div_two : sigmaK K (Ioo (be θ) (3 * π / 2)) = 0 := by
  obtain ⟨p, hp, hpa, hp1⟩ := capθ_exists_cornerL hθ0 hθ1 hK
  refine sigmaK_Ioo_eq_zero_of_wedge hK.isCompact hK.nonempty hp ?_ ?_ hpa ?_
  · simp only [be]; linarith
  · simp only [be]; linarith
  · rw [hK.supp_floor, inner_u_three_pi_div_two, hp1, neg_zero]

/-- `σ_K((−π/2, α(0))) = 0` for a `θ`-cap. -/
theorem sigmaK_Ioo_neg_pi_div_two_al : sigmaK K (Ioo (-(π / 2)) (al θ 0)) = 0 := by
  obtain ⟨p, hp, hpa, hp1⟩ := capθ_exists_cornerR hθ0 hθ1 hK
  refine sigmaK_Ioo_eq_zero_of_wedge hK.isCompact hK.nonempty hp ?_ ?_ ?_ hpa
  · simp only [al]; linarith
  · simp only [al]; linarith
  · have h2 := supportFn_add_two_pi K (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, hK.supp_floor] at h2
    rw [← h2, inner_eq, u_coord_zero, u_coord_one, cos_neg, sin_neg, cos_pi_div_two,
      sin_pi_div_two, hp1]
    ring

/-- **The cap contributes only on `J` and the floor** (proof of Proposition 9.6.5). -/
theorem setIntegral_cap_eq {f : ℝ → ℝ} (hf0 : f (3 * π / 2) = 0) :
    ∫ ψ in Ioc (-(π / 2)) (3 * π / 2), f ψ ∂(sigmaK K) =
      ∫ ψ in Icc (al θ 0) (be θ), f ψ ∂(sigmaK K) := by
  have hal : -(π / 2) < al θ 0 := by simp only [al]; linarith
  have hbe : be θ < 3 * π / 2 := by simp only [be]; linarith
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
    (fun x hx => ⟨hal.trans_le hx.1, hx.2.trans hbe.le⟩) ?_
  have hN : sigmaK K (Ioo (-(π / 2)) (al θ 0) ∪ Ioo (be θ) (3 * π / 2)) = 0 :=
    measure_union_null (sigmaK_Ioo_neg_pi_div_two_al hθ0 hθ1 hK)
      (sigmaK_Ioo_be_three_pi_div_two hθ0 hθ1 hK)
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

end Corners

/-! ## The area along Minkowski segments -/

/-- The mixed area form `V₂(A, B) = ∫_{−π/2}^{3π/2} (h_A h_B − h_A' h_B')`, `h' = e⁺`. -/
def volB (A B : Set ℝ²) : ℝ :=
  ∫ t in (-(π / 2))..(-(π / 2) + 2 * π), (supportFn A t * supportFn B t - edgeMax A t * edgeMax B t)

theorem intervalIntegrable_volB (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B)
    (hBne : B.Nonempty) (a b : ℝ) :
    IntervalIntegrable (fun t => supportFn A t * supportFn B t - edgeMax A t * edgeMax B t)
      volume a b :=
  (((continuous_supportFn hA hAne).mul (continuous_supportFn hB hBne)).intervalIntegrable a b).sub
    (intervalIntegrable_edgeMax_mul hA hAne hB hBne a b)

theorem volumeReal_eq_volB (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty) :
    volume.real A = volB A A / 2 := by
  rw [volumeReal_eq_integral_sq_sub_sq_of_convex hA hAc hAne (-(π / 2)), volB]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- **The area is quadratic along Minkowski segments** (Lemma 8.3.2, Lemma 9.1.2). -/
theorem volumeReal_mix_expand (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBc : Convex ℝ B) (hBne : B.Nonempty) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    volume.real (mix l A B) =
      (1 - l) ^ 2 * volume.real A + l * (1 - l) * volB A B + l ^ 2 * volume.real B := by
  rw [volumeReal_eq_volB (isCompact_mix hA hB) (convex_mix hAc hBc) (nonempty_mix hAne hBne),
    volumeReal_eq_volB hA hAc hAne, volumeReal_eq_volB hB hBc hBne]
  have iAA := intervalIntegrable_volB hA hAne hA hAne (-(π / 2)) (-(π / 2) + 2 * π)
  have iAB := intervalIntegrable_volB hA hAne hB hBne (-(π / 2)) (-(π / 2) + 2 * π)
  have iBB := intervalIntegrable_volB hB hBne hB hBne (-(π / 2)) (-(π / 2) + 2 * π)
  have hpt : ∀ t, supportFn (mix l A B) t * supportFn (mix l A B) t -
      edgeMax (mix l A B) t * edgeMax (mix l A B) t =
      (1 - l) ^ 2 * (supportFn A t * supportFn A t - edgeMax A t * edgeMax A t) +
        (2 * (l * (1 - l))) * (supportFn A t * supportFn B t - edgeMax A t * edgeMax B t) +
        l ^ 2 * (supportFn B t * supportFn B t - edgeMax B t * edgeMax B t) := fun t => by
    rw [supportFn_mix hA hAne hB hBne hl0 hl1, edgeMax_mix hA hAne hB hBne hl0 hl1]; ring
  rw [volB]
  simp only [hpt]
  rw [intervalIntegral.integral_add ((iAA.const_mul _).add (iAB.const_mul _)) (iBB.const_mul _),
    intervalIntegral.integral_add (iAA.const_mul _) (iAB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← volB, ← volB, ← volB]
  ring

/-- **The linear coefficient of the area** (first variation, Lemma 9.3.2 for a full turn):
`V₂(A, B) − 2|A| = ∫_{(−π/2, 3π/2]} (h_B − h_A) dσ_A`. -/
theorem volB_sub_two_mul_volumeReal (hA : IsCompact A) (hAc : Convex ℝ A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) :
    volB A B - 2 * volume.real A =
      ∫ ψ in Ioc (-(π / 2)) (3 * π / 2), (supportFn B ψ - supportFn A ψ) ∂(sigmaK A) := by
  have e3 : (3 : ℝ) * π / 2 = -(π / 2) + 2 * π := by ring
  have hle : -(π / 2) ≤ -(π / 2) + 2 * π := by linarith [pi_pos]
  rw [e3, integral_sub (integrableOn_supportFn_sigmaK' hB hBne A _ _)
      (integrableOn_supportFn_sigmaK' hA hAne A _ _),
    integral_Ioc_supportFn_sigmaK hB hBne hA hAne hle,
    integral_Ioc_supportFn_sigmaK hA hAne hA hAne hle,
    supportFn_add_two_pi, supportFn_add_two_pi, edgeMax_add_two_pi,
    volumeReal_eq_volB hA hAc hAne, volB, volB]
  have h1 : ∫ t in (-(π / 2))..(-(π / 2) + 2 * π),
      (supportFn B t * supportFn A t - edgeMax B t * edgeMax A t) =
      ∫ t in (-(π / 2))..(-(π / 2) + 2 * π),
      (supportFn A t * supportFn B t - edgeMax A t * edgeMax B t) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [h1]
  ring

end AngledSofa.Acute.Conc96
