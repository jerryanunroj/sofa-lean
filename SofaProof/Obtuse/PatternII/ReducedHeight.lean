import SofaProof.Obtuse.PatternII.ReducedWidth
import SofaProof.Obtuse.PartialII.Result

/-!
# Pattern II: sets of reduced height (Section 17.9)

## Main results

* `lem1791`: **Lemma 17.9.1** (slice bound), `|S| ≤ μ / sin(γ/2)` for a set of pattern II of
  height at most `μ`. (Here `sin(γ/2) = cos(θ/2)`.)
* `lem1733`: **Lemma 17.3.3** (scaling): a set of pattern II of height `μ ∈ (0, 1]`, rescaled by
  `Θ(z) = (z − (0, m))/μ`, lies in `K₁ ∖ N_ξ(K₁)` for the cap `K₁` of full height cut out by its
  support lines, `1 + ξ = 1/μ`; `K₁` satisfies `(C_ξ)` and `|S| = μ² |Θ(S)| ≤ μ² A_ξ(K₁)`.
* `thm1794_of`: **Theorem 17.9.4** from Proposition 17.9.3 (`Prop1793`).

## Named step

* `Prop1793`: **Proposition 17.9.3** (loss under rescaling),
  `A_ξ(K) ≤ (1 + ξ)² T(θ) − ξ(1 − ξ/2) ℓ` for every cap of full height satisfying `(C_ξ)`,
  `ξ ≥ 0`, where `ℓ = s ϱ_A(0)` is the horizontal edge of the teardrop. Its proof uses
  Theorem 17.4.2 for general `ξ` (`A_ξ ≤ Q_II − (ξ/s)∫(F + G) + ξ² N₀`; only `ξ = 0` is
  formalized, as `thm1742`), the identity of Theorem 17.8.1 (`qIIIdentity`) and Lemma 17.9.2
  (the midpoint variation).

## Deviation from the printed proof

The printed proof of Theorem 17.9.4 splits at `μ = 1/3` and compares with a triangle in the
teardrop. We split at `μ = 1/2`: then `μ / cos(θ/2) ≤ 1/(2 cos(θ/2)) ≤ 1/s < T(θ)` by
`one_div_sin_lt_Tarea`, and the scaling case only needs `0 < ξ < 1`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal Pointwise

variable {θ : ℝ}

/-! ## Lemma 17.9.1 -/

/-- Cavalieri's principle for a set between two horizontal lines. -/
theorem volume_le_of_slices_between {A : Set ℝ²} (hA : MeasurableSet A) {m M L : ℝ} (hL : 0 ≤ L) (hstrip : ∀ p ∈ A, m ≤ p 1 ∧ p 1 ≤ M)
    (hslice : ∀ y, volume {x : ℝ | !₂[x, y] ∈ A} ≤ ENNReal.ofReal L) :
    volume A ≤ ENNReal.ofReal ((M - m) * L) := by
  rw [volume_eq_lintegral_horizR hA]
  calc ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A}
      ≤ ∫⁻ y, (Icc m M).indicator (fun _ => ENNReal.ofReal L) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Icc m M
        · rw [indicator_of_mem hy]; exact hslice y
        · rw [indicator_of_notMem hy]
          have : {x : ℝ | !₂[x, y] ∈ A} = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => hy ?_
            have h := hstrip _ hx
            simpa using h
          rw [this, measure_empty]
    _ = ENNReal.ofReal ((M - m) * L) := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul hL, mul_comm]

/-- **Lemma 17.9.1** (slice bound): a set `S ∈ S_II` between the heights `m ≤ M` has
`|S| ≤ (M − m)/sin(γ/2)`, `sin(γ/2) = cos(θ/2)`. At time `(θ − π)/2` the bisector of the two
outer normals is horizontal, so every horizontal line meets the hallway in a segment of length
`sec(θ/2)` (Lemma 3.3.3). -/
theorem lem1791 (hθ0 : 0 < θ) (hθπ : θ < π) {S : Set ℝ²} (hS : S ∈ classII θ) {m M : ℝ}
    (hstrip : ∀ p ∈ S, m ≤ p 1 ∧ p 1 ≤ M) :
    volume S ≤ ENNReal.ofReal ((M - m) / cos (θ / 2)) := by
  obtain ⟨hc, -, hL⟩ := hS
  have hpi := pi_pos
  set t₀ := (θ - π) / 2 with ht₀
  obtain ⟨y, hy⟩ := hL t₀ ⟨by rw [ht₀]; linarith, by rw [ht₀]; linarith⟩
  have hC : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : cos (al θ t₀) = cos (θ / 2) := by
    rw [show al θ t₀ = -(θ / 2) by simp only [al, ht₀]; ring, cos_neg]
  have h2 : cos (be t₀) = cos (θ / 2) := by
    rw [show be t₀ = θ / 2 by simp only [be, ht₀]; ring]
  rw [div_eq_mul_one_div]
  refine volume_le_of_slices_between hc.measurableSet (by positivity) hstrip fun yy => ?_
  set a := ⟪y, u (al θ t₀)⟫ - yy * sin (al θ t₀) with ha
  set b := ⟪y, u (be t₀)⟫ - yy * sin (be t₀) with hb
  calc volume {x : ℝ | !₂[x, yy] ∈ S}
      ≤ volume (Icc ((min a b - 1) / cos (θ / 2)) (min a b / cos (θ / 2))) := by
        refine measure_mono fun x hx => ?_
        have := mem_hallAt_iff_sub.1 (hy hx)
        rw [inner_sub_left, inner_sub_left, inner_vec_u, inner_vec_u, h1, h2] at this
        obtain ⟨hA, hB, hAB⟩ := this
        have hm1 := min_le_left a b
        have hm2 := min_le_right a b
        constructor
        · rw [div_le_iff₀ hC]
          rcases hAB with h | h <;> linarith
        · rw [le_div_iff₀ hC]
          exact le_min (by linarith) (by linarith)
    _ = ENNReal.ofReal (1 / cos (θ / 2)) := by
        rw [Real.volume_Icc]; congr 1; field_simp; ring

/-! ## Lemma 17.3.3 -/

/-- Scaling by `μ⁻¹` widens the hallway to width `μ⁻¹ = 1 + ξ`. -/
theorem smul_mem_LXi {t μ : ℝ} (hμ : 0 < μ) {q z v : ℝ²} (hz : z ∈ LII θ t q) :
    μ⁻¹ • (z + v) ∈ LXi θ t (μ⁻¹ - 1) (μ⁻¹ • (q + v)) := by
  have e : μ⁻¹ • (z + v) - μ⁻¹ • (q + v) = μ⁻¹ • (z - q) := by
    rw [← smul_sub]; congr 1; abel
  have hμ' : 0 < μ⁻¹ := inv_pos.2 hμ
  obtain ⟨⟨h1, h2⟩, hW⟩ := hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e, real_inner_smul_left]
    have := mul_le_mul_of_nonneg_left h1 hμ'.le; linarith
  · rw [e, real_inner_smul_left]
    have := mul_le_mul_of_nonneg_left h2 hμ'.le; linarith
  · rintro ⟨k1, k2⟩
    rw [e, real_inner_smul_left] at k1 k2
    exact hW ⟨neg_of_mul_neg_right k1 hμ'.le, neg_of_mul_neg_right k2 hμ'.le⟩

/-- **Lemma 17.3.3** (scaling). Let `S ∈ S_II` have `m ≤ z₂ ≤ M` on `S`, with both values
attained, and height `μ = M − m ∈ (0, 1]`. Put `c = (0, (m + M)/2)`, `Θ(z) = (z − c)/μ`,
`1 + ξ = 1/μ`, and let `K₁ = K(Θ(S))`. Then `K₁` is a cap of full height,
`Θ(S) ⊆ K₁ ∖ N_ξ(K₁)`, `K₁` satisfies `(C_ξ)`, and `|S| = μ² |Θ(S)|`. -/
theorem lem1733 (h0 : π / 2 < θ) (h1 : θ < π) {S : Set ℝ²} (hS : S ∈ classII θ) {pm pM : ℝ²}
    (hpm : pm ∈ S) (hpM : pM ∈ S) (hstrip : ∀ p ∈ S, pm 1 ≤ p 1 ∧ p 1 ≤ pM 1)
    (hμ0 : 0 < pM 1 - pm 1) (hμ1 : pM 1 - pm 1 ≤ 1) :
    let μ := pM 1 - pm 1
    let T := (fun p => μ⁻¹ • (-!₂[0, (pm 1 + pM 1) / 2] + p)) '' S
    IsCapII θ (capII θ T) ∧ IsFullHeight (capII θ T) ∧
      T ⊆ capII θ T \ nicheXi (capII θ T) θ (μ⁻¹ - 1) ∧ CondCXi (capII θ T) θ (μ⁻¹ - 1) ∧
      volume S = ENNReal.ofReal (μ ^ 2) * volume T := by
  intro μ T
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hsθ := Crossings.sinθ_pos h0 h1
  have hc := (one_add_cos_pos hθ0 h1).ne'
  have hγ : 0 ≤ π - θ := by linarith
  set c : ℝ² := !₂[0, (pm 1 + pM 1) / 2]
  have hμ' : 0 < μ⁻¹ := inv_pos.2 hμ0
  have hξ : 0 ≤ μ⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ hμ0]; exact hμ1
  obtain ⟨hcpt, hH, hL⟩ := (mem_classII_iff hθ0 h1).1 hS
  have hΘ1 : ∀ p : ℝ², (μ⁻¹ • (-c + p)) 1 = (p 1 - (pm 1 + pM 1) / 2) / μ := by
    intro p; simp [c, div_eq_inv_mul]; ring
  -- `Θ(S)` lies in `H` and meets both lines
  have hTH : T ⊆ Hc := by
    rintro _ ⟨p, hp, rfl⟩
    have := hstrip p hp
    show -(1 / 2) ≤ _ ∧ _ ≤ 1 / 2
    rw [hΘ1]
    constructor
    · rw [le_div_iff₀ hμ0]; linarith
    · rw [div_le_iff₀ hμ0]; linarith
  have hTp : μ⁻¹ • (-c + pM) ∈ T ∧ (μ⁻¹ • (-c + pM)) 1 = 1 / 2 := by
    refine ⟨⟨pM, hpM, rfl⟩, ?_⟩
    rw [hΘ1, div_eq_iff hμ0.ne']; ring
  have hTm : μ⁻¹ • (-c + pm) ∈ T ∧ (μ⁻¹ • (-c + pm)) 1 = -(1 / 2) := by
    refine ⟨⟨pm, hpm, rfl⟩, ?_⟩
    rw [hΘ1, div_eq_iff hμ0.ne']; ring
  have hTc : IsCompact T := hcpt.image (by fun_prop)
  have hne : T.Nonempty := ⟨_, hTp.1⟩
  have hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' T) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' T) := fun t _ =>
    ⟨bddAbove_inner_of_isCompact hTc _, bddAbove_inner_of_isCompact hTc _⟩
  -- the widened hallways
  have hLX : ∀ t ∈ Icc 0 (π - θ), ∃ q, T ⊆ LXi θ t (μ⁻¹ - 1) q := by
    intro t ht
    obtain ⟨q, hq⟩ := hL t ht
    refine ⟨μ⁻¹ • (q + (cH - c)), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have := smul_mem_LXi (v := cH - c) hμ0 (hq p hp)
    rwa [show p - cH + (cH - c) = -c + p by abel] at this
  have hK := isCapII_capII hsθ hγ hne hTH hb
  have hFH : IsFullHeight (capII θ T) :=
    isFullHeight_capII hTH hb ⟨_, hTp.1, hTp.2⟩ ⟨_, hTm.1, hTm.2⟩
  have hN : nicheXi (capII θ T) θ (μ⁻¹ - 1) = nicheXi T θ (μ⁻¹ - 1) :=
    nicheXi_congr (fun t ht => dataA_capII hne hTH hb ht) (fun t ht => dataB_capII hne hTH hb ht)
  have hsub : T ⊆ capII θ T \ nicheXi (capII θ T) θ (μ⁻¹ - 1) := by
    intro z hz
    refine ⟨subset_capII hTH hb hz, ?_⟩
    rw [hN]
    rintro ⟨-, hz'⟩
    obtain ⟨t, ht, hW⟩ := mem_iUnion₂.1 hz'
    obtain ⟨q, hq⟩ := hLX t (Ioo_subset_Icc_self ht)
    exact subset_LXi_qXi hsθ.ne' hc hq hz hW
  refine ⟨hK, hFH, hsub, condCXi_of h0 h1 hK hξ (hsub hTp.1) hTp.2 (hsub hTm.1) hTm.2, ?_⟩
  -- areas
  have himg : T = μ⁻¹ • ((fun z => z + -c) '' S) := by
    rw [← Set.image_smul, image_image]
    exact image_congr fun p _ => by rw [add_comm]
  have hvol : volume T = ENNReal.ofReal (μ⁻¹ ^ 2) * volume S := by
    rw [himg, Measure.addHaar_smul, volume_translate, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hμ' 2)]
  rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    mul_inv_cancel₀ hμ0.ne', one_pow, ENNReal.ofReal_one, one_mul]

/-! ## Theorem 17.9.4 -/

/-- **Proposition 17.9.3** (loss under rescaling): for `π/2 < θ < π` and `ξ ≥ 0`, every cap `K`
of full height satisfying `(C_ξ)` has `A_ξ(K) ≤ (1 + ξ)² T(θ) − ξ(1 − ξ/2) ℓ`, where
`ℓ = s ϱ_A(0)` is the length of the horizontal edge of the teardrop. -/
def Prop1793 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ξ : ℝ, 0 ≤ ξ → ∀ K : Set ℝ², IsCapII θ K → IsFullHeight K →
    CondCXi K θ ξ →
      areaXi K θ ξ ≤ ENNReal.ofReal ((1 + ξ) ^ 2 * Tarea θ -
        ξ * (1 - ξ / 2) * (sin θ * Teardrop.ρA θ 0))

/-- **Theorem 17.9.4** (sets of reduced height) from Proposition 17.9.3: for `π/2 < θ < π`,
every `S ∈ S_II` that misses either edge of `P` has `|S| < T(θ)`. Heights `μ ≤ 1/2` are
handled by the slice bound (Lemma 17.9.1) and `1/s < T(θ)`; larger heights by scaling
(Lemma 17.3.3) and Proposition 17.9.3. -/
theorem thm1794_of (h1793 : Prop1793) : Thm1794 := by
  intro θ h0 h1 S hS hmiss
  have hT := Monotonicity.Tarea_pos h0.le h1
  have hA : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hsθ := hA.sin_pos
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, measure_empty]; exact ENNReal.ofReal_pos.2 hT
  have hcpt : IsCompact S := hS.1
  have hcont : ContinuousOn (fun p : ℝ² => p 1) S := by fun_prop
  obtain ⟨pm, hpm, hmin⟩ := hcpt.exists_isMinOn hne hcont
  obtain ⟨pM, hpM, hmax⟩ := hcpt.exists_isMaxOn hne hcont
  have hstrip : ∀ p ∈ S, pm 1 ≤ p 1 ∧ p 1 ≤ pM 1 := fun p hp =>
    ⟨isMinOn_iff.1 hmin p hp, isMaxOn_iff.1 hmax p hp⟩
  have hP := hS.2.1
  have hm0 : 0 ≤ pm 1 := (hP hpm).1
  have hM1 : pM 1 ≤ 1 := (hP hpM).2
  have hmM : pm 1 ≤ pM 1 := (hstrip pm hpm).2
  -- the height is less than one
  have hμ1 : pM 1 - pm 1 < 1 := by
    rcases hmiss with h | h
    · have := h pm hpm
      have : 0 < pm 1 := lt_of_le_of_ne hm0 (Ne.symm this)
      linarith
    · have := h pM hpM
      have : pM 1 < 1 := lt_of_le_of_ne hM1 this
      linarith
  set μ := pM 1 - pm 1 with hμ
  by_cases hsmall : μ ≤ 1 / 2
  · -- the slice bound
    have hC : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    refine (lem1791 (by linarith [pi_pos]) h1 hS hstrip).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hT).2 ?_)
    have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
      rw [← sin_two_mul]; ring_nf
    have hs2 : sin (θ / 2) ≤ 1 := sin_le_one _
    have hlt := one_div_sin_lt_Tarea h0 h1
    have hμ0 : 0 ≤ μ := by linarith
    have : μ / cos (θ / 2) ≤ 1 / sin θ := by
      rw [div_le_div_iff₀ hC hsθ, h2]
      have := mul_le_mul_of_nonneg_right hs2 hC.le
      have := mul_le_mul_of_nonneg_left this hμ0
      nlinarith
    exact this.trans_lt hlt
  · -- scaling and Proposition 17.9.3
    rw [not_le] at hsmall
    have hμ0 : 0 < μ := by linarith
    obtain ⟨hK, hFH, hsub, hCX, hvol⟩ := lem1733 h0 h1 hS hpm hpM hstrip hμ0 hμ1.le
    set ξ := μ⁻¹ - 1
    have hξ : 0 ≤ ξ := by
      simp only [ξ]; rw [sub_nonneg, one_le_inv₀ hμ0]; exact hμ1.le
    have hξ2 : ξ < 1 := by
      simp only [ξ]; rw [sub_lt_iff_lt_add, inv_lt_comm₀ hμ0 (by norm_num)]; linarith
    have hξ0 : 0 < ξ := by
      simp only [ξ]; rw [sub_pos, one_lt_inv₀ hμ0]; exact hμ1
    have hB := h1793 θ h0 h1 ξ hξ _ hK hFH hCX
    have hℓ := mul_pos hsθ hA.ρA_zero_pos
    rw [hvol]
    calc ENNReal.ofReal (μ ^ 2) * volume _
        ≤ ENNReal.ofReal (μ ^ 2) * ENNReal.ofReal ((1 + ξ) ^ 2 * Tarea θ -
            ξ * (1 - ξ / 2) * (sin θ * Teardrop.ρA θ 0)) :=
          by gcongr; exact (measure_mono hsub).trans hB
      _ = ENNReal.ofReal (μ ^ 2 * ((1 + ξ) ^ 2 * Tarea θ -
            ξ * (1 - ξ / 2) * (sin θ * Teardrop.ρA θ 0))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ < ENNReal.ofReal (Tarea θ) := by
          refine (ENNReal.ofReal_lt_ofReal_iff hT).2 ?_
          have e : μ * (1 + ξ) = 1 := by simp only [ξ]; field_simp; ring
          have : 0 < μ ^ 2 * (ξ * (1 - ξ / 2) * (sin θ * Teardrop.ρA θ 0)) := by
            have : 0 < 1 - ξ / 2 := by linarith
            positivity
          have e2 : μ ^ 2 * (1 + ξ) ^ 2 = 1 := by rw [← mul_pow, e, one_pow]
          have e3 : μ ^ 2 * ((1 + ξ) ^ 2 * Tarea θ -
              ξ * (1 - ξ / 2) * (sin θ * Teardrop.ρA θ 0)) =
              Tarea θ - μ ^ 2 * (ξ * (1 - ξ / 2) * (sin θ * Teardrop.ρA θ 0)) := by
            linear_combination Tarea θ * e2
          rw [e3]; linarith

end AngledSofa.Obtuse
