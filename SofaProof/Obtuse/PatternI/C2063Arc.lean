import SofaProof.Obtuse.PatternI.C2063Defs
import SofaProof.Obtuse.PatternI.C2063Gam
import SofaProof.Obtuse.PatternI.C2076Len4
import SofaProof.Obtuse.PatternI.S1911Lem1911

/-!
# Theorem 20.6.3: the boundary by arc length

For the layer limits in the proof of Theorem 20.6.3 ("dH¹(p) = r/(e · n) dφ") we parametrize the
whole boundary of a convex body by arc length. We use `γ = gam K a b` (`C2076Len2.lean`) with the
normal range `(a, b] = (−π/2, 3π/2]`, clamped to `I = [arcFn a, arcFn b]` so that it is
continuous on `ℝ`.

## Main statements

* `A2063.gamC_mem_edge`: `γ(x) ∈ e_K(φ(x))` on `I`.
* `A2063.hausdorff_image_le`, `A2063.le_hausdorff_image`: `H¹(γ(S)) = |S|` for measurable
  `S ⊆ I` (from the length–measure identity on the full circle and subadditivity).
* `A2063.injOn`: `γ` is injective off a measurable null set `D ⊆ I`.
* `A2063.normal_unique`: where `γ'(x) = v_{φ(x)}`, the outer normal at `γ(x)` is unique.
* `A2063.frontier_subset`: for a cap, `∂K ⊆ γ(I)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

namespace A2063

/-- The ends of the normal range `(a, b] = (−π/2, 3π/2]`. -/
abbrev na : ℝ := -(π / 2)
abbrev nb : ℝ := π / 2 + π

/-- The arc-length interval `I = [arcFn a, arcFn b]`. -/
def Iarc (K : Set ℝ²) : Set ℝ := Icc (arcFn K na) (arcFn K nb)

/-- `φ(x)`: the outer normal angle at arc length `x`. -/
def phiA (K : Set ℝ²) (x : ℝ) : ℝ := phiOf K na nb x

/-- The clamp of `x` to `I`. -/
def clampA (K : Set ℝ²) (x : ℝ) : ℝ := max (arcFn K na) (min x (arcFn K nb))

/-- The arc-length parametrization of `∂K`, clamped to `I`. -/
def gamC (K : Set ℝ²) (x : ℝ) : ℝ² := gam K na nb (clampA K x)

variable {K : Set ℝ²}

theorem na_le_nb : na ≤ nb := by simp only [na, nb]; linarith [pi_pos]

theorem nb_sub_na : nb - na = 2 * π := by simp only [na, nb]; ring

section Basic

variable (hK : IsCompact K) (hne : K.Nonempty)
include hK hne

theorem arcFn_le : arcFn K na ≤ arcFn K nb := arcFn_mono hK hne na_le_nb

theorem clampA_mem (x : ℝ) : clampA K x ∈ Iarc K :=
  ⟨le_max_left _ _, max_le (arcFn_le hK hne) (min_le_right _ _)⟩

theorem clampA_eq {x : ℝ} (hx : x ∈ Iarc K) : clampA K x = x := by
  unfold clampA; rw [min_eq_left hx.2, max_eq_right hx.1]

theorem gamC_eq {x : ℝ} (hx : x ∈ Iarc K) : gamC K x = gam K na nb x := by
  rw [gamC, clampA_eq hK hne hx]

theorem continuous_clampA : Continuous (clampA K) := by
  unfold clampA; fun_prop

theorem continuous_gamC : Continuous (gamC K) := by
  have h := (lipschitzOn_gam hK hne na_le_nb).continuousOn
  exact h.comp_continuous (continuous_clampA hK hne) (clampA_mem hK hne)

theorem image_gamC {S : Set ℝ} (hS : S ⊆ Iarc K) : gamC K '' S = gam K na nb '' S :=
  image_congr fun x hx => gamC_eq hK hne (hS hx)

/-- `γ(x) ∈ e_K(φ(x))` for `x ∈ I`. -/
theorem gam_mem_edge (hcv : Convex ℝ K) {x : ℝ} (hx : x ∈ Iarc K) :
    gam K na nb x ∈ edge K (phiA K x) := by
  have hab := na_le_nb
  set φ := phiA K x with hφ
  have hφm : φ ∈ Icc na nb := phiOf_mem hK hne hab hx.2
  have h1 : x ≤ arcFn K φ := le_arcFn_phiOf hK hne hab hx.2
  set t := arcFn K φ - x with ht
  set ℓ := edgeLength K φ
  have hℓ : 0 ≤ ℓ := edgeLength_nonneg hK hne φ
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have htℓ : t ≤ ℓ := by
    rcases eq_or_lt_of_le hφm.1 with he | hlt
    · have : arcFn K φ = arcFn K na := by rw [show φ = na from he.symm]
      have : t = 0 := by simp only [t]; linarith [hx.1]
      rw [this]; exact hℓ
    · have : arcFn K φ - edgeLength K φ ≤ x := arcFn_sub_le_of_phiOf hK hne hab hx.2 hlt
      simp only [t]; linarith
  have e : gam K na nb x = vtxP K φ - t • v φ := rfl
  rw [e, edge_eq_segment hK hne hcv]
  rcases eq_or_lt_of_le hℓ with h0 | hpos
  · have : t = 0 := le_antisymm (h0 ▸ htℓ) ht0
    rw [this, zero_smul, sub_zero]
    exact right_mem_segment _ _ _
  · refine ⟨t / ℓ, 1 - t / ℓ, div_nonneg ht0 hℓ, by
      rw [sub_nonneg, div_le_one hpos]; exact htℓ, by ring, ?_⟩
    have hv := vtxP_sub_vtxM K φ
    rw [sub_eq_iff_eq_add] at hv
    rw [hv]
    have : t / ℓ * ℓ = t := div_mul_cancel₀ _ hpos.ne'
    rw [show (t / ℓ) • (vtxM K φ) + (1 - t / ℓ) • (ℓ • v φ + vtxM K φ) =
      vtxM K φ + ((1 - t / ℓ) * ℓ) • v φ by module]
    rw [show ℓ • v φ + vtxM K φ - t • v φ = vtxM K φ + (ℓ - t) • v φ by module]
    congr 2
    rw [sub_mul, one_mul, this]

theorem gamC_mem_edge (hcv : Convex ℝ K) {x : ℝ} (hx : x ∈ Iarc K) :
    gamC K x ∈ edge K (phiA K x) := by
  rw [gamC_eq hK hne hx]; exact gam_mem_edge hK hne hcv hx

theorem gamC_mem (hcv : Convex ℝ K) (x : ℝ) : gamC K x ∈ K := by
  have := gam_mem_edge hK hne hcv (clampA_mem hK hne x)
  exact this.1

/-- `H¹(γ(T)) ≤ |T|` for `T ⊆ I`. -/
theorem hausdorff_image_le {T : Set ℝ} (hT : T ⊆ Iarc K) :
    Measure.hausdorffMeasure 1 (gamC K '' T) ≤ volume T := by
  rw [image_gamC hK hne hT]
  have h := ((lipschitzOn_gam hK hne na_le_nb).mono hT).hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real] at h
  exact h

theorem volume_Iarc_ne_top : volume (Iarc K) ≠ ⊤ := by
  rw [Iarc, Real.volume_Icc]; exact ENNReal.ofReal_ne_top

end Basic

section Body

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hint : (interior K).Nonempty)
include hK hcv hint

theorem hne' : K.Nonempty := hint.mono interior_subset

/-- `∂K` with normals in `(−π/2, 3π/2]` lies in `γ(I)`. -/
theorem normSet_subset : normSet K (Ioc na nb) ⊆ gamC K '' Iarc K := by
  have hne := hne' hK hcv hint
  rw [image_gamC hK hne subset_rfl]
  exact normSet_subset_image hK hne na_le_nb hcv

/-- `H¹(γ(I)) = |I|`. -/
theorem hausdorff_image_Iarc :
    Measure.hausdorffMeasure 1 (gamC K '' Iarc K) = volume (Iarc K) := by
  have hne := hne' hK hcv hint
  refine le_antisymm (hausdorff_image_le hK hne subset_rfl) ?_
  have h := hausdorffMeasure_normSet_Ioc hK hcv hint na_le_nb (le_of_eq nb_sub_na)
  rw [sigmaK_Ioc hK hne] at h
  rw [Iarc, Real.volume_Icc, ← h]
  exact measure_mono (normSet_subset hK hcv hint)

/-- `H¹(γ(S)) ≥ |S|` for measurable `S ⊆ I`. -/
theorem le_hausdorff_image {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ Iarc K) :
    volume S ≤ Measure.hausdorffMeasure 1 (gamC K '' S) := by
  have hne := hne' hK hcv hint
  have hfin : volume (Iarc K \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_Iarc_ne_top hK hne) (measure_mono sdiff_subset)
  have h1 : volume S + volume (Iarc K \ S) = volume (Iarc K) := by
    have hI : MeasurableSet (Iarc K) := measurableSet_Icc
    have := measure_union (μ := volume) (disjoint_sdiff_right : Disjoint S (Iarc K \ S))
      (hI.diff hS)
    rw [union_diff_cancel hSI] at this
    exact this.symm
  have h2 : volume (Iarc K) ≤ Measure.hausdorffMeasure 1 (gamC K '' S) + volume (Iarc K \ S) := by
    rw [← hausdorff_image_Iarc hK hcv hint]
    calc Measure.hausdorffMeasure 1 (gamC K '' Iarc K)
        = Measure.hausdorffMeasure 1 (gamC K '' S ∪ gamC K '' (Iarc K \ S)) := by
          rw [← image_union, union_diff_cancel hSI]
      _ ≤ Measure.hausdorffMeasure 1 (gamC K '' S) +
            Measure.hausdorffMeasure 1 (gamC K '' (Iarc K \ S)) := measure_union_le _ _
      _ ≤ _ := add_le_add_right (hausdorff_image_le hK hne sdiff_subset) _
  rw [← h1] at h2
  exact ENNReal.le_of_add_le_add_right hfin h2

/-- `H¹(γ(S)) = |S|` for measurable `S ⊆ I`. -/
theorem hausdorff_image_eq {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ Iarc K) :
    Measure.hausdorffMeasure 1 (gamC K '' S) = volume S :=
  le_antisymm (hausdorff_image_le hK (hne' hK hcv hint) hSI) (le_hausdorff_image hK hcv hint hS hSI)

/-- The points of `A` whose image is also the image of a point of `C`, where `I = A ⊔ C` and
`C` is closed, form a null set. -/
theorem null_overlap {A C : Set ℝ} (hA : MeasurableSet A) (hC : IsClosed C)
    (hAC : Disjoint A C) (hU : A ∪ C = Iarc K) :
    MeasurableSet (A ∩ gamC K ⁻¹' (gamC K '' C)) ∧ volume (A ∩ gamC K ⁻¹' (gamC K '' C)) = 0 := by
  have hne := hne' hK hcv hint
  have hCI : C ⊆ Iarc K := hU ▸ subset_union_right
  have hAI : A ⊆ Iarc K := hU ▸ subset_union_left
  have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset hC hCI
  have hE : MeasurableSet (A ∩ gamC K ⁻¹' (gamC K '' C)) :=
    hA.inter ((hCc.image (continuous_gamC hK hne)).isClosed.preimage
      (continuous_gamC hK hne)).measurableSet
  refine ⟨hE, ?_⟩
  set E := A ∩ gamC K ⁻¹' (gamC K '' C)
  have hfin : volume (A \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_Iarc_ne_top hK hne) (measure_mono (sdiff_subset.trans hAI))
  have hfinC : volume C ≠ ⊤ := ne_top_of_le_ne_top (volume_Iarc_ne_top hK hne) (measure_mono hCI)
  have h1 : volume (Iarc K) = volume A + volume C := by
    rw [← hU, measure_union hAC hC.measurableSet]
  have h2 : volume (Iarc K) ≤ volume (A \ E) + volume C := by
    rw [← hausdorff_image_Iarc hK hcv hint]
    have hsub : gamC K '' Iarc K ⊆ gamC K '' (A \ E) ∪ gamC K '' C := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← hU] at hx
      rcases hx with hx | hx
      · by_cases hxE : x ∈ E
        · exact Or.inr hxE.2
        · exact Or.inl ⟨x, ⟨hx, hxE⟩, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add (hausdorff_image_le hK hne (sdiff_subset.trans hAI))
      (hausdorff_image_le hK hne hCI)
  have h3 : volume A ≤ volume (A \ E) := by
    rw [h1] at h2; exact ENNReal.le_of_add_le_add_right hfinC h2
  have h4 : volume (A \ E) + volume (A ∩ E) = volume A := measure_sdiff_add_inter A hE
  rw [inter_eq_right.2 inter_subset_left] at h4
  have : volume (A \ E) + volume E ≤ volume (A \ E) + 0 := by rw [add_zero, h4]; exact h3
  exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).1 this) bot_le

/-- The set `D ⊆ I` off which `γ` is injective. -/
def Dset (K : Set ℝ²) : Set ℝ :=
  ⋃ q : ℚ, ((Iarc K ∩ Iio (q : ℝ)) ∩ gamC K ⁻¹' (gamC K '' (Iarc K ∩ Ici (q : ℝ)))) ∪
    ((Iarc K ∩ Ioi (q : ℝ)) ∩ gamC K ⁻¹' (gamC K '' (Iarc K ∩ Iic (q : ℝ))))

theorem Dset_meas_null : MeasurableSet (Dset K) ∧ volume (Dset K) = 0 := by
  have h1 : ∀ q : ℚ, MeasurableSet ((Iarc K ∩ Iio (q : ℝ)) ∩
      gamC K ⁻¹' (gamC K '' (Iarc K ∩ Ici (q : ℝ)))) ∧ volume ((Iarc K ∩ Iio (q : ℝ)) ∩
      gamC K ⁻¹' (gamC K '' (Iarc K ∩ Ici (q : ℝ)))) = 0 := fun q =>
    null_overlap hK hcv hint (measurableSet_Icc.inter measurableSet_Iio)
      (isClosed_Icc.inter isClosed_Ici)
      (by rw [Set.disjoint_left]; rintro x ⟨-, hx⟩ ⟨-, hx'⟩
          exact absurd (mem_Ici.1 hx') (not_le.2 (mem_Iio.1 hx)))
      (by rw [← inter_union_distrib_left, Iio_union_Ici, inter_univ])
  have h2 : ∀ q : ℚ, MeasurableSet ((Iarc K ∩ Ioi (q : ℝ)) ∩
      gamC K ⁻¹' (gamC K '' (Iarc K ∩ Iic (q : ℝ)))) ∧ volume ((Iarc K ∩ Ioi (q : ℝ)) ∩
      gamC K ⁻¹' (gamC K '' (Iarc K ∩ Iic (q : ℝ)))) = 0 := fun q =>
    null_overlap hK hcv hint (measurableSet_Icc.inter measurableSet_Ioi)
      (isClosed_Icc.inter isClosed_Iic)
      (by rw [Set.disjoint_left]; rintro x ⟨-, hx⟩ ⟨-, hx'⟩
          exact absurd (mem_Iic.1 hx') (not_le.2 (mem_Ioi.1 hx)))
      (by rw [← inter_union_distrib_left, union_comm, Iic_union_Ioi, inter_univ])
  refine ⟨MeasurableSet.iUnion fun q => (h1 q).1.union (h2 q).1, ?_⟩
  exact measure_iUnion_null fun q => measure_union_null (h1 q).2 (h2 q).2

/-- `γ` is injective on `I ∖ D`. -/
theorem injOn : InjOn (gamC K) (Iarc K \ Dset K) := by
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    apply hx.2
    refine mem_iUnion.2 ⟨q, Or.inl ⟨⟨hx.1, hq1⟩, ⟨y, ⟨hy.1, hq2.le⟩, hxy.symm⟩⟩⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    apply hx.2
    refine mem_iUnion.2 ⟨q, Or.inr ⟨⟨hx.1, hq2⟩, ⟨y, ⟨hy.1, hq1.le⟩, hxy.symm⟩⟩⟩

theorem edge_congr {ψ ψ' : ℝ} (h : u ψ = u ψ') : edge K ψ = edge K ψ' := by
  have hp : proj ψ = proj ψ' := funext fun p => by simp only [proj, h]
  simp only [edge, supportLine, line, supportFn, hp, h]

/-- **The normal is unique** where `γ'(x) = v_{φ(x)}`. -/
theorem normal_unique {x : ℝ} (hx : x ∈ Ioo (arcFn K na) (arcFn K nb))
    (hd : HasDerivAt (gamC K) (v (phiA K x)) x) {ψ : ℝ} (hψ : gamC K x ∈ edge K ψ) :
    u ψ = u (phiA K x) := by
  have hne := hne' hK hcv hint
  set φ := phiA K x
  have hmax : IsLocalMax (fun y => ⟪gamC K y, u ψ⟫) x := by
    refine Filter.Eventually.of_forall fun y => ?_
    show ⟪gamC K y, u ψ⟫ ≤ ⟪gamC K x, u ψ⟫
    rw [hψ.2]
    exact le_supportFn hK (gamC_mem hK hne hcv y) ψ
  have hder : HasDerivAt (fun y => ⟪gamC K y, u ψ⟫) ⟪v φ, u ψ⟫ x := by
    have := hd.inner ℝ (hasDerivAt_const x (u ψ))
    simpa using this
  have h0 : ⟪v φ, u ψ⟫ = 0 := hmax.hasDerivAt_eq_zero hder
  have hdec := decomp_u_v φ (u ψ)
  rw [show ⟪u ψ, v φ⟫ = 0 by rw [real_inner_comm]; exact h0, zero_smul, add_zero] at hdec
  set c := ⟪u ψ, u φ⟫
  have hc : |c| = 1 := by
    have := congrArg norm hdec
    rwa [norm_u, norm_smul, norm_u, mul_one, Real.norm_eq_abs, eq_comm] at this
  rcases abs_eq (zero_le_one' ℝ) |>.1 hc with h1 | h1
  · rw [hdec, h1, one_smul]
  · exfalso
    have hu : u ψ = u (φ + π) := by rw [hdec, h1, u_add_pi, neg_one_smul]
    rw [edge_congr hK hcv hint hu] at hψ
    exact not_mem_edge_add_pi hK hint (gamC_mem_edge hK hne hcv ⟨hx.1.le, hx.2.le⟩) hψ

end Body

/-- For a cap, `∂K ⊆ normSet K (−π/2, 3π/2]`. -/
theorem frontier_subset_normSet {θ : ℝ} (hK : IsCapI θ K) (hθ0 : 0 ≤ θ) (hθ : θ < π) :
    frontier K ⊆ normSet K (Ioc na nb) := by
  intro p hp
  have hKc := hK.isCompact
  have hpK : p ∈ K := hKc.isClosed.frontier_subset hp
  have hp0 : 0 ≤ p 1 := (hK.subset hpK).1
  have hp1 : p 1 ≤ 1 := (hK.subset hpK).2
  rw [mem_normSet]
  rcases eq_or_lt_of_le hp0 with h0 | h0
  · -- the floor: normal `3π/2`
    refine ⟨nb, ⟨by simp only [na, nb]; linarith [pi_pos], le_rfl⟩, hpK, ?_⟩
    have hz : ∀ z : ℝ², ⟪z, u nb⟫ = -(z 1) := fun z => by
      rw [nb, u_add_pi, inner_neg_right, inner_u_pi_div_two]
    show ⟪p, u nb⟫ = supportFn K nb
    refine le_antisymm (le_supportFn hKc hpK nb) ?_
    rw [hz, ← h0, neg_zero]
    refine csSup_le (hK.nonempty.image _) ?_
    rintro _ ⟨z, hz', rfl⟩
    show ⟪z, u nb⟫ ≤ 0
    rw [hz]; linarith [(hK.subset hz').1]
  rcases eq_or_lt_of_le hp1 with h1 | h1
  · refine ⟨π / 2, ⟨by simp only [na]; linarith [pi_pos], by simp only [nb]; linarith [pi_pos]⟩,
      hpK, ?_⟩
    show ⟪p, u (π / 2)⟫ = supportFn K (π / 2)
    rw [inner_u_pi_div_two, hK.supp_top, h1]
  · obtain ⟨ψ, hψ, hpe⟩ := exists_mem_edge_of_mem_frontier hK hθ0 hp h0 h1
    exact ⟨ψ, ⟨by simp only [na]; linarith [hψ.1], by simp only [nb]; linarith [hψ.2]⟩, hpe⟩

theorem frontier_subset {θ : ℝ} (hK : IsCapI θ K) (hθ0 : 0 ≤ θ) (hθ : θ < π)
    (hint : (interior K).Nonempty) : frontier K ⊆ gamC K '' Iarc K :=
  (frontier_subset_normSet hK hθ0 hθ).trans (normSet_subset hK.isCompact hK.convex hint)

end A2063

end AngledSofa.Obtuse.PatternI.C2076
