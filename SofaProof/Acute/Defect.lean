import SofaProof.Acute.PolyBalance

/-!
# Lemma 6.4.3 and Theorem 6.5.4

`tauθ` (Definition 6.4.2) is stated, as in Lemma 6.4.3, through one-dimensional Hausdorff
measures: for `φ ∉ Φ` it is `H¹(∂N_Θ(K) ∩ ℓ(φ, h_K(φ) − 1))`, and for `φ ∈ Φ` it is
`σ_K({φ + π}) − H¹(N_Θ(K) ∩ ℓ(φ, 0))`. The balancing argument (`IsMaxPolyCapθ.balanced` in
`PolyBalance.lean`) works with the graph quantities `sigmaHθ` and `tauHθ`, which measure the
projections to the `x`-axis of the polyline pieces. This file proves that the two agree for
every polygon cap and every `φ ∈ Θ⋄`, and deduces Theorem 6.5.4.

## Main statements

* `hausdorffMeasure_lineOver`: a subset of the line `ℓ(s, c)` lying over `X ⊆ ℝ` has
  `H¹ = |X| / sin s`.
* `hausdorffMeasure_edge`: `H¹(e_K(t)) = σ_K({t})` (the edge length) for convex bodies.
* `edgeLength_eq_sigmaHθ`: `σ_K({φ}) = sigmaHθ` for `φ ∈ Θ⋄`.
* `tauθ_eq_tauHθ_of_not_mem`, `tauθ_eq_tauHθ_of_mem`: **Lemma 6.4.3**, `τ_K(φ) = tauHθ`.
* `IsMaxPolyCapθ.isBalancedθ`, `thm654`: **Theorem 6.5.4**, every maximum polygon cap is
  balanced.

These results only use `0 < sin φ` for `φ ∈ Θ⋄` and the polygon-cap structure; the setup
`PolySetupθ` is the one of Chapter 6.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ}

/-! ## One-dimensional measure on a line -/

/-- The points of the line `ℓ(s, c)` whose first coordinate lies in `X`. -/
def lineOver (s c : ℝ) (X : Set ℝ) : Set ℝ² := {p | ⟪p, u s⟫ = c ∧ p 0 ∈ X}

theorem inner_u_eq_iff_lineFn {s : ℝ} (hs : 0 < sin s) (c : ℝ) (p : ℝ²) :
    ⟪p, u s⟫ = c ↔ p 1 = lineFn s c (p 0) := by
  constructor
  · intro h
    exact le_antisymm ((le_lineFn_iff hs c p).2 h.le) ((lineFn_le_iff hs c p).2 h.ge)
  · intro h
    exact le_antisymm ((le_lineFn_iff hs c p).1 h.le) ((lineFn_le_iff hs c p).1 h.ge)

theorem lineOver_eq_image {s : ℝ} (hs : 0 < sin s) (c : ℝ) (X : Set ℝ) :
    lineOver s c X =
      AffineMap.lineMap (!₂[0, lineFn s c 0] : ℝ²) (!₂[1, lineFn s c 1] : ℝ²) '' X := by
  ext p
  simp only [lineOver, mem_ofPred_eq, mem_image, inner_u_eq_iff_lineFn hs]
  constructor
  · rintro ⟨h1, h0⟩
    refine ⟨p 0, h0, ext_two ?_ ?_⟩
    · simp [AffineMap.lineMap_apply_module]
    · simp [AffineMap.lineMap_apply_module, h1, lineFn]
      ring
  · rintro ⟨x, hx, rfl⟩
    simp [AffineMap.lineMap_apply_module, lineFn, hx, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- A subset of the line `ℓ(s, c)` lying over `X` has one-dimensional measure `|X| / sin s`. -/
theorem hausdorffMeasure_lineOver {s : ℝ} (hs : 0 < sin s) (c : ℝ) (X : Set ℝ) :
    Measure.hausdorffMeasure 1 (lineOver s c X) = ENNReal.ofReal (sin s)⁻¹ * volume X := by
  rw [lineOver_eq_image hs, hausdorffMeasure_lineMap_image, hausdorffMeasure_real,
    ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, coe_nndist,
    EuclideanSpace.dist_eq]
  congr 2
  rw [Fin.sum_univ_two]
  simp only [lineFn, Real.dist_eq, sq_abs, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have hs0 : sin s ≠ 0 := hs.ne'
  rw [← Real.sqrt_sq (inv_nonneg.2 hs.le)]
  congr 1
  field_simp
  nlinarith [sin_sq_add_cos_sq s]

/-- The edge `e_K(t)` of a convex body has one-dimensional measure `σ_K({t})`. -/
theorem hausdorffMeasure_edge {K : Set ℝ²} (hKc : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) (t : ℝ) :
    Measure.hausdorffMeasure 1 (edge K t) = ENNReal.ofReal (edgeLength K t) := by
  rw [edge_eq_segment hKc hne hcv, hausdorffMeasure_segment, edist_dist, dist_eq_norm,
    norm_sub_rev, vtxP_sub_vtxM, norm_smul, norm_v, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (edgeLength_nonneg hKc hne t)]

theorem subsingleton_lineFn_eq {s s' c c' : ℝ} (hs : sin s ≠ 0)
    (h : cos s / sin s ≠ cos s' / sin s' ∨ (s = s' ∧ c ≠ c')) :
    {x | lineFn s c x = lineFn s' c' x}.Subsingleton := by
  intro x hx y hy
  simp only [mem_ofPred_eq, lineFn_eq] at hx hy
  rcases h with h | ⟨rfl, hc⟩
  · have e : (cos s / sin s - cos s' / sin s') * (x - y) = 0 := by linear_combination hy - hx
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) h
    · linarith
  · exfalso
    exact hc ((div_left_inj' hs).1 (by linarith))

/-- A finite set does not change the Lebesgue measure. -/
theorem volume_eq_of_subset_union {A B Z : Set ℝ} (h1 : A ⊆ B) (h2 : B ⊆ A ∪ Z)
    (hZ : Z.Finite) : volume B = volume A :=
  le_antisymm ((measure_mono h2).trans ((measure_union_le A Z).trans
    (by rw [hZ.measure_zero, add_zero]))) (measure_mono h1)

/-! ## Finitely many crossings -/

section Crossings

variable (hP : PolySetupθ θ ω Θ)
include hP

theorem subsingleton_lineFn_eq_of_mem {s s' c c' : ℝ} (hs : s ∈ diamondθFin θ ω Θ)
    (hs' : s' ∈ diamondθFin θ ω Θ) (h : s ≠ s' ∨ c ≠ c') :
    {x | lineFn s c x = lineFn s' c' x}.Subsingleton := by
  refine subsingleton_lineFn_eq (hP.sin_pos hs).ne' ?_
  by_cases hss : s = s'
  · subst hss
    exact Or.inr ⟨rfl, h.resolve_left (not_not.2 rfl)⟩
  · exact Or.inl fun he => hss (hP.cot_injOn hs hs' he)

theorem finite_floorF_eq (h : ℝ → ℝ) {φ c : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ)
    (hc : ∀ s ∈ fanθFin θ ω, s ≠ φ ∨ h s - 1 ≠ c) :
    {x | floorFθ θ ω h x = lineFn φ c x}.Finite := by
  refine (((fanθFin θ ω) : Set ℝ).toFinite.biUnion fun s hs =>
    (subsingleton_lineFn_eq_of_mem hP (mem_diamondθFin_of_fan hs) hφ
      (hc s hs)).finite).subset ?_
  intro x hx
  obtain ⟨s, hs, he⟩ := floorF_memθ h x
  exact mem_biUnion hs (show lineFn s (h s - 1) x = lineFn φ c x from he.symm.trans hx)

theorem finite_roofU_eq (h : ℝ → ℝ) {φ c : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ)
    (hc : ∀ s ∈ diamondθFin θ ω Θ, s ≠ φ ∨ h s ≠ c) :
    {x | roofUθ θ ω Θ h x = lineFn φ c x}.Finite := by
  refine (((diamondθFin θ ω Θ) : Set ℝ).toFinite.biUnion fun s hs =>
    (subsingleton_lineFn_eq_of_mem hP hs hφ (hc s hs)).finite).subset ?_
  intro x hx
  obtain ⟨s, hs, he⟩ := roofU_memθ h x
  exact mem_biUnion hs (show lineFn s (h s) x = lineFn φ c x from he.symm.trans hx)

end Crossings

/-! ## Lemma 6.4.3 -/

section Lemma643

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

/-- The edge `e_K(φ)`, `φ ∈ Θ⋄`, lies over the set where the roof uses the line of normal
`φ`. -/
theorem edge_eq_lineOver (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    edge K φ = lineOver φ (supportFn K φ) (actUθ θ ω Θ (supportFn K) φ ∩
      {x | floorFθ θ ω (supportFn K) x ≤ roofUθ θ ω Θ (supportFn K) x}) := by
  have hsφ := hP.sin_pos hφ
  ext p
  have hmem : p ∈ K ↔ p ∈ capHθ θ ω Θ (supportFn K) := by rw [capH_supportFnθ hP hK]
  have hU : roofUθ θ ω Θ (supportFn K) (p 0) ≤ lineFn φ (supportFn K φ) (p 0) :=
    Finset.inf'_le (fun s => lineFn s (supportFn K s) (p 0)) hφ
  simp only [edge, supportLine, line, mem_inter_iff, mem_ofPred_eq, hmem, capHθ, lineOver,
    actUθ, inner_u_eq_iff_lineFn hsφ]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [h3] at h1 h2
    exact ⟨h3, le_antisymm hU h2, h1.trans h2⟩
  · rintro ⟨h3, h4, h5⟩
    rw [h3]
    exact ⟨⟨h4 ▸ h5, h4.ge⟩, rfl⟩

/-- `σ_K({φ}) = sigmaHθ(φ)` for `φ ∈ Θ⋄`. -/
theorem edgeLength_eq_sigmaHθ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω Θ) : edgeLength K φ = sigmaHθ θ ω Θ (supportFn K) φ := by
  have hsφ := hP.sin_pos hφ
  have e := hausdorffMeasure_edge hK.1.isCompact hK.1.nonempty hK.1.convex φ
  have hfin := finite_floorF_eq hP (supportFn K) hφ (c := supportFn K φ) fun s _ => by
    by_cases hs : s = φ
    · exact Or.inr (by rw [hs]; linarith)
    · exact Or.inl hs
  rw [edge_eq_lineOver hP hK hφ, hausdorffMeasure_lineOver hsφ,
    volume_eq_of_subset_union (A := actUθ θ ω Θ (supportFn K) φ ∩ posUθ θ ω Θ (supportFn K))
      (B := actUθ θ ω Θ (supportFn K) φ ∩
        {x | floorFθ θ ω (supportFn K) x ≤ roofUθ θ ω Θ (supportFn K) x})
      (fun x hx => ⟨hx.1, show floorFθ θ ω (supportFn K) x ≤ roofUθ θ ω Θ (supportFn K) x from
        le_of_lt hx.2⟩) ?_ hfin] at e
  · have := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hsφ.le),
      ENNReal.toReal_ofReal (edgeLength_nonneg hK.1.isCompact hK.1.nonempty φ)] at this
    rw [sigmaHθ, ← this, measureReal_def]
    field_simp
  · rintro x ⟨hx1, hx2⟩
    have hx2' : floorFθ θ ω (supportFn K) x ≤ roofUθ θ ω Θ (supportFn K) x := hx2
    rcases lt_or_eq_of_le hx2' with hlt | heq
    · exact Or.inl ⟨hx1, hlt⟩
    · exact Or.inr (show floorFθ θ ω (supportFn K) x = lineFn φ (supportFn K φ) x from
        heq.trans hx1)

/-- **Lemma 6.4.3(1).** For `φ ∈ Θ⋄ ∖ Φ`, `τ_K(φ) = H¹(∂N_Θ(K) ∩ ℓ(φ, h_K(φ) − 1))` is the
graph quantity `tauHθ(φ)`. -/
theorem tauθ_eq_tauHθ_of_not_mem (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω Θ) (hφF : φ ∉ fanθFin θ ω) :
    tauθ θ ω Θ K φ = tauHθ θ ω Θ hP.nonempty (supportFn K) φ := by
  have hsφ := hP.sin_pos hφ
  have hpin : φ ∉ pinnedθ θ ω := by
    intro hm
    apply hφF
    rcases hm with hm | hm
    · rw [hm]; exact al_mem_fanθFin θ ω
    · rw [mem_singleton_iff.1 hm]; exact pi_div_two_mem_fanθFin θ ω
  rw [tauθ, if_neg hpin, polyNicheθ_eq_nicheHθ hP hK.1]
  set h := supportFn K with hh
  set N := nicheHθ θ ω Θ hP.nonempty h with hN
  set c := h φ - 1 with hc
  set A := actRθ θ Θ hP.nonempty h φ ∩ posRθ θ ω Θ hP.nonempty h with hA
  set Z := actFθ θ ω h φ with hZ
  have hZf : Z.Finite := finite_floorF_eq hP h hφ (c := c) fun s hs =>
    Or.inl fun he => hφF (he ▸ hs)
  have hcont0 : Continuous fun q : ℝ² => q 0 := by fun_prop
  have hcont1 : Continuous fun q : ℝ² => q 1 := by fun_prop
  have hcf : Continuous fun q : ℝ² => floorFθ θ ω h (q 0) :=
    (continuous_floorFθ h).comp hcont0
  have hcr : Continuous fun q : ℝ² => roofRθ θ Θ hP.nonempty h (q 0) :=
    (continuous_roofRθ hP.nonempty h).comp hcont0
  -- the lower inclusion
  have hlow : lineOver φ c A ⊆ frontier N ∩ line φ c := by
    rintro p ⟨hpl, hpx⟩
    refine ⟨?_, hpl⟩
    have hp1 : p 1 = lineFn φ c (p 0) := (inner_u_eq_iff_lineFn hsφ c p).1 hpl
    have hR : roofRθ θ Θ hP.nonempty h (p 0) = p 1 := hpx.1.trans hp1.symm
    have hpos : floorFθ θ ω h (p 0) < roofRθ θ Θ hP.nonempty h (p 0) := hpx.2
    have hnot : p ∉ N := fun hpN => lt_irrefl _ (hR ▸ hpN.2)
    refine ⟨?_, fun hi => hnot (interior_subset hi)⟩
    set g : ℝ → ℝ² := fun δ => p - δ • (!₂[0, 1] : ℝ²) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    have hg0 : g 0 = p := by simp [hg]
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g δ ∈ N := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) <
        roofRθ θ Θ hP.nonempty h (p 0) - floorFθ θ ω h (p 0) by linarith)] with δ hδ
      have e0 : g δ 0 = p 0 := by simp [hg]
      have e1 : g δ 1 = p 1 - δ := by simp [hg]
      show floorFθ θ ω h (g δ 0) ≤ g δ 1 ∧ g δ 1 < roofRθ θ Θ hP.nonempty h (g δ 0)
      rw [e0, e1]
      constructor <;> linarith [hδ.1, hδ.2]
    have ht : Tendsto g (𝓝[>] 0) (𝓝 p) := by
      rw [← hg0]; exact hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht hev
  -- the upper inclusion
  have hup : frontier N ∩ line φ c ⊆ lineOver φ c (A ∪ Z) := by
    rintro p ⟨hfr, hpl⟩
    have hp1 : p 1 = lineFn φ c (p 0) := (inner_u_eq_iff_lineFn hsφ c p).1 hpl
    refine ⟨hpl, ?_⟩
    have hcl : closure N ⊆ {q : ℝ² | floorFθ θ ω h (q 0) ≤ q 1 ∧
        q 1 ≤ roofRθ θ Θ hP.nonempty h (q 0)} :=
      closure_minimal (fun q hq => ⟨hq.1, hq.2.le⟩)
        ((isClosed_le hcf hcont1).inter (isClosed_le hcont1 hcr))
    have hint : {q : ℝ² | floorFθ θ ω h (q 0) < q 1 ∧
        q 1 < roofRθ θ Θ hP.nonempty h (q 0)} ⊆ interior N :=
      interior_maximal (fun q hq => ⟨hq.1.le, hq.2⟩)
        ((isOpen_lt hcf hcont1).inter (isOpen_lt hcont1 hcr))
    obtain ⟨h1, h2⟩ := hcl hfr.1
    rcases eq_or_lt_of_le h1 with he | hlt
    · exact Or.inr (show floorFθ θ ω h (p 0) = lineFn φ c (p 0) by rw [he, hp1])
    · rcases eq_or_lt_of_le h2 with he2 | hlt2
      · exact Or.inl ⟨(show roofRθ θ Θ hP.nonempty h (p 0) = lineFn φ c (p 0) from
          he2.symm.trans hp1), hlt.trans_le h2⟩
      · exact absurd (hint ⟨hlt, hlt2⟩) hfr.2
  have hvol : volume (A ∪ Z) = volume A :=
    volume_eq_of_subset_union subset_union_left le_rfl hZf
  have hH : Measure.hausdorffMeasure 1 (frontier N ∩ line φ c) =
      ENNReal.ofReal (sin φ)⁻¹ * volume A := by
    refine le_antisymm ?_ ?_
    · calc _ ≤ Measure.hausdorffMeasure 1 (lineOver φ c (A ∪ Z)) := measure_mono hup
        _ = _ := by rw [hausdorffMeasure_lineOver hsφ, hvol]
    · rw [← hausdorffMeasure_lineOver hsφ c]
      exact measure_mono hlow
  have hF1 : volume.real (Z ∩ posUθ θ ω Θ h) = 0 := by
    rw [measureReal_def, measure_mono_null inter_subset_left (hZf.measure_zero volume),
      ENNReal.toReal_zero]
  have hF2 : volume.real (Z ∩ posRθ θ ω Θ hP.nonempty h) = 0 := by
    rw [measureReal_def, measure_mono_null inter_subset_left (hZf.measure_zero volume),
      ENNReal.toReal_zero]
  rw [hH, tauHθ, ← hZ, hF1, hF2, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (inv_nonneg.2 hsφ.le), ← hA, measureReal_def]
  field_simp
  ring

/-- **Lemma 6.4.3(2).** For `φ ∈ Φ`, `τ_K(φ) = σ_K({φ + π}) − H¹(N_Θ(K) ∩ ℓ(φ, 0))` is the
graph quantity `tauHθ(φ)`. -/
theorem tauθ_eq_tauHθ_of_mem (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφF : φ ∈ fanθFin θ ω) :
    tauθ θ ω Θ K φ = tauHθ θ ω Θ hP.nonempty (supportFn K) φ := by
  have hφ : φ ∈ diamondθFin θ ω Θ := mem_diamondθFin_of_fan hφF
  have hsφ := hP.sin_pos hφ
  have hpin : φ ∈ pinnedθ θ ω := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [tauθ, if_pos hpin, polyNicheθ_eq_nicheHθ hP hK.1]
  set h := supportFn K with hh
  have hφ1 : h φ = 1 := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    exacts [hK.1.supp_end, hK.1.supp_top]
  have hπ : h (φ + π) = 0 := by
    rcases mem_fanθFin.1 hφF with rfl | rfl
    · exact hK.1.supp_end_pi
    · rw [show π / 2 + π = 3 * π / 2 by ring]; exact hK.1.supp_floor
  have hfge : ∀ x, lineFn φ (h φ - 1) x ≤ floorFθ θ ω h x := fun x =>
    Finset.le_sup' (fun s => lineFn s (h s - 1) x) hφF
  have hmem : ∀ p, p ∈ K ↔ p ∈ capHθ θ ω Θ h := fun p => by rw [hh, capH_supportFnθ hP hK]
  have hline : ∀ p : ℝ², ⟪p, u (φ + π)⟫ = supportFn K (φ + π) ↔
      p 1 = lineFn φ (h φ - 1) (p 0) := by
    intro p
    rw [← hh, hπ, hφ1, sub_self, ← inner_u_eq_iff_lineFn hsφ, u_add_pi, inner_neg_right, neg_eq_zero]
  -- the edge `e_K(φ + π)` lies over the floor piece
  have hedge : edge K (φ + π) = lineOver φ (h φ - 1)
      (actFθ θ ω h φ ∩ {x | floorFθ θ ω h x ≤ roofUθ θ ω Θ h x}) := by
    ext p
    simp only [edge, supportLine, line, mem_inter_iff, mem_ofPred_eq, hmem, capHθ, lineOver,
      actFθ, hline, inner_u_eq_iff_lineFn hsφ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h3] at h1 h2
      exact ⟨h3, le_antisymm h1 (hfge _), h1.trans h2⟩
    · rintro ⟨h3, h4, h5⟩
      rw [h3]
      exact ⟨⟨h4.le, h4 ▸ h5⟩, rfl⟩
  -- the niche on the side `ℓ(φ, 0)`
  have hniche : nicheHθ θ ω Θ hP.nonempty h ∩ line φ (h φ - 1) =
      lineOver φ (h φ - 1) (actFθ θ ω h φ ∩ posRθ θ ω Θ hP.nonempty h) := by
    ext p
    simp only [nicheHθ, line, mem_inter_iff, mem_ofPred_eq, lineOver, actFθ, posRθ,
      inner_u_eq_iff_lineFn hsφ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h3] at h1 h2
      have h4 := le_antisymm h1 (hfge _)
      exact ⟨h3, h4, h4 ▸ h2⟩
    · rintro ⟨h3, h4, h5⟩
      rw [h3]
      exact ⟨⟨h4.le, h4 ▸ h5⟩, rfl⟩
  have hR : actRθ θ Θ hP.nonempty h φ ∩ posRθ θ ω Θ hP.nonempty h = ∅ := by
    ext x
    simp only [actRθ, posRθ, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    have := hfge x
    linarith
  have hfin := finite_roofU_eq hP h hφ (c := h φ - 1) fun s _ => by
    by_cases hs : s = φ
    · exact Or.inr (by rw [hs]; linarith)
    · exact Or.inl hs
  have e := hausdorffMeasure_edge hK.1.isCompact hK.1.nonempty hK.1.convex (φ + π)
  rw [hedge, hausdorffMeasure_lineOver hsφ,
    volume_eq_of_subset_union (A := actFθ θ ω h φ ∩ posUθ θ ω Θ h)
      (B := actFθ θ ω h φ ∩ {x | floorFθ θ ω h x ≤ roofUθ θ ω Θ h x})
      (fun x hx => ⟨hx.1, show floorFθ θ ω h x ≤ roofUθ θ ω Θ h x from le_of_lt hx.2⟩)
      ?_ hfin] at e
  · have e' := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hsφ.le),
      ENNReal.toReal_ofReal (edgeLength_nonneg hK.1.isCompact hK.1.nonempty _)] at e'
    rw [hniche, hausdorffMeasure_lineOver hsφ, tauHθ, hR, measureReal_empty, zero_add, ← e',
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hsφ.le), measureReal_def,
      measureReal_def]
    field_simp
  · rintro x ⟨hx1, hx2⟩
    have hx2' : floorFθ θ ω h x ≤ roofUθ θ ω Θ h x := hx2
    rcases lt_or_eq_of_le hx2' with hlt | heq
    · exact Or.inl ⟨hx1, hlt⟩
    · exact Or.inr (show roofUθ θ ω Θ h x = lineFn φ (h φ - 1) x from heq.symm.trans hx1)

/-- **Lemma 6.4.3.** `τ_K(φ)` is the graph quantity `tauHθ(φ)` for every `φ ∈ Θ⋄`. -/
theorem tauθ_eq_tauHθ (hK : IsPolyCapθ θ ω Θ K) {φ : ℝ} (hφ : φ ∈ diamondθFin θ ω Θ) :
    tauθ θ ω Θ K φ = tauHθ θ ω Θ hP.nonempty (supportFn K) φ := by
  by_cases hF : φ ∈ fanθFin θ ω
  · exact tauθ_eq_tauHθ_of_mem hP hK hF
  · exact tauθ_eq_tauHθ_of_not_mem hP hK hφ hF

/-- **Theorem 6.5.4.** Every maximum polygon cap is balanced. -/
theorem IsMaxPolyCapθ.isBalancedθ (hK : IsMaxPolyCapθ θ ω Θ K) : IsBalancedθ θ ω Θ K := by
  intro φ hφ
  rw [edgeLength_eq_sigmaHθ hP hK.1 hφ, IsMaxPolyCapθ.balanced hP hK hφ,
    tauθ_eq_tauHθ hP hK.1 hφ]

end Lemma643

theorem thm654 : Thm654 := fun _ _ _ _ hs hΘ hK => hK.isBalancedθ ⟨hs, hΘ⟩

end AngledSofa.Acute
