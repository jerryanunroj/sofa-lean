import SofaProof.Paper.Ch11_T1123
import SofaProof.Acute.Uniq2Side
import SofaProof.Acute.PolyMirror
import SofaProof.Acute.Interfaces

/-!
# Theorem 11.2.2 (the side-length inequality) in its printed `σ`-form

**Theorem 11.2.2.** For `0 < ω < θ` every maximum polygon cap and every balanced maximum cap
satisfies `σ_K({π/2}) ≥ w°_K`, `σ_K({π/2 − ε}) ≥ z°_K`. The same inequalities hold for any
ω-cap `K` obtained as a limit of polygon caps `K_i` with `E_{Θ_i}(K_i) → 0`.

Here `ε = θ − ω`, `w°_K = gapWInfθ θ ω K`, `z°_K = gapZInfθ θ ω K` (Section 11.2.1,
`Ch11_L1121.lean`), and `σ_K` is the surface area measure `Sofa.sigmaK K`. The inequalities are
stated in `ℝ≥0∞` as `ENNReal.ofReal w°_K ≤ σ_K({π/2})`, which is the printed inequality (for
`w°_K < 0` it is trivially true on both sides, since `σ_K ≥ 0`). This is exactly the form of the
hypotheses of `Paper.theorem1123`.

## Main statements

* `theorem1122_lim`: the limit clause, for an ω-cap `K` that is the Hausdorff limit of polygon
  caps `K_i` with arbitrary angle sets `Θ_i` (finite subsets of `(0, ω)`, `IsAngleSet`) and
  `E_{Θ_i}(K_i) → 0`;
* `theorem1122_maxPoly`: every maximum polygon cap, with an arbitrary angle set `Θ`;
* `theorem1122_balanced`: every balanced maximum cap;
* `theorem1122_defectLimit`: the limit clause for the repository's `IsDefectLimit` (dyadic
  meshes), a special case of `theorem1122_lim`;
* `theorem1123_maxPoly`, `theorem1123_balanced`, `theorem1123_lim`, `theorem1123_defectLimit`:
  **Theorem 11.2.3** (Corner lemma) for these caps with no side-length hypothesis, by feeding
  Theorem 11.2.2 into `Paper.theorem1123`.

## Proof

The first inequality follows from the segment forms (`IsMaxPolyCapθ.mem_top_segment`,
`IsPolyCapθ.mem_top_segment_of_defect`, the argument of `IsDefectLimit.mem_top_segment`): the
top edge of `K` contains both `C = (tan(ε/2), 1)` and `C − (w°_K, 0)`, so its length `σ_K({π/2})`
(`sigmaK_singleton`) is at least `w°_K` (`t1122_sigma_top_of_segment`).

The second inequality is the first one for the reflection `RK` (Lemma 5.3.3), as in the printed
proof: "Reflection preserves the total positive defect and takes `w°_K` to `z°_{RK}`". For an
arbitrary angle set `Θ` the reflection maps polygon caps with angle set `Θ` to polygon caps with
angle set `ω − Θ` (`t1122_isPolyCapθ_mirrorθ`) and preserves the total positive defect
(`t1122_totalDefectθ_mirrorθ`); these generalize the symmetric-`Θ` lemmas of
`Acute/PolyMirror.lean`. Then `z°_K = w°_{RK}` (`gapZInfθ_eq_gapWInfθ_mirror`) and
`σ_{RK}({π/2}) = σ_K({α(ω)}) = σ_K({π/2 − ε})` (`edgeLength_mirrorθ`).

The range is that of Chapter 11: `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`) with `ω < θ`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute AngledSofa.Acute.PolyMirror
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ### Reflection of polygon caps with an arbitrary angle set -/

section Mirror

variable {Θ Θ' : Finset ℝ}

/-- The reflected angle set `ω − Θ`. -/
def t1122ReflAngles (ω : ℝ) (Θ : Finset ℝ) : Finset ℝ := Θ.image fun s => ω - s

theorem t1122_mem_reflAngles {s : ℝ} (hs : s ∈ Θ) : ω - s ∈ t1122ReflAngles ω Θ :=
  Finset.mem_image.2 ⟨s, hs, rfl⟩

theorem t1122_reflAngles_mem {s : ℝ} (hs : s ∈ t1122ReflAngles ω Θ) : ω - s ∈ Θ := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
  rwa [sub_sub_cancel]

theorem t1122_isAngleSet_reflAngles (hΘ : IsAngleSet ω Θ) :
    IsAngleSet ω (t1122ReflAngles ω Θ) := by
  refine ⟨hΘ.1.image _, fun s hs => ?_⟩
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
  have := hΘ.2 r hr
  constructor <;> linarith [this.1, this.2]

/-- The reflection `φ ↦ α(ω) + π/2 − φ` maps the normals of a polygon cap with angle set `Θ` to
those of one with angle set `Θ'`, up to multiples of `2π`, when `ω − Θ ⊆ Θ'`. -/
theorem t1122_polyCapAngles_reflect (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ') {φ : ℝ}
    (hφ : φ ∈ polyCapAnglesθ θ ω Θ) :
    ∃ φ' ∈ polyCapAnglesθ θ ω Θ', u (al θ ω + π / 2 - φ') = u φ := by
  rcases hφ with ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hφ) | hφ
  · exact ⟨be (ω - s), Or.inl (Or.inl (Or.inr ⟨ω - s, hΘ s hs, rfl⟩)), by rw [refl_be]⟩
  · refine ⟨al θ (ω - s), Or.inl (Or.inl (Or.inl ⟨ω - s, hΘ s hs, rfl⟩)), ?_⟩
    rw [refl_al]
  · rcases hφ with rfl | rfl
    · exact ⟨π / 2, Or.inl (Or.inr (by simp)), by congr 1; ring⟩
    · exact ⟨al θ ω, Or.inl (Or.inr (by simp)), by congr 1; ring⟩
  · rcases hφ with rfl | rfl
    · refine ⟨3 * π / 2, Or.inr (by simp), ?_⟩
      rw [← u_add_two_pi]; congr 1; ring
    · refine ⟨al θ ω + π, Or.inr (by simp), ?_⟩
      rw [← u_add_two_pi (al θ ω + π / 2 - (al θ ω + π))]; congr 1; ring

/-- The mirror image of a polygon cap with angle set `Θ` is a polygon cap with angle set `Θ'`
when `ω − Θ ⊆ Θ'`. -/
theorem t1122_isPolyCapθ_mirrorθ (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ') (hK : IsPolyCapθ θ ω Θ K) :
    IsPolyCapθ θ ω Θ' (mirrorθ θ ω '' K) := by
  refine ⟨hK.1.image_mirrorθ, ?_⟩
  ext p
  simp only [mem_mirrorθ_image, mem_iInter₂, hpLe, mem_ofPred_eq, supportFn_mirrorθ]
  constructor
  · intro hp φ' _
    have := le_supportFn hK.1.isCompact hp (al θ ω + π / 2 - φ')
    rwa [inner_mirrorθ_u', refl_refl] at this
  · intro hp
    rw [hK.2]
    refine mem_iInter₂.2 fun φ hφ => ?_
    obtain ⟨φ', hφ', he⟩ := t1122_polyCapAngles_reflect hΘ hφ
    have := hp φ' hφ'
    simp only [hpLe, mem_ofPred_eq]
    rw [← supportFn_congr_u K he, ← he, inner_mirrorθ_u', refl_refl]
    exact this

/-- `N_{Θ'}(RK) = R N_Θ(K)` when `Θ' = ω − Θ`. -/
theorem t1122_polyNicheθ_mirrorθ (h₁ : ∀ s ∈ Θ, ω - s ∈ Θ') (h₂ : ∀ s ∈ Θ', ω - s ∈ Θ)
    (K : Set ℝ²) :
    polyNicheθ θ ω Θ' (mirrorθ θ ω '' K) = mirrorθ θ ω '' polyNicheθ θ ω Θ K := by
  ext p
  rw [mem_mirrorθ_image]
  simp only [polyNicheθ, mem_inter_iff, mem_iUnion₂, mirrorθ_mem_fanθ_iff]
  refine and_congr_right fun _ => ⟨fun ⟨t, ht, hpt⟩ => ⟨ω - t, h₂ t ht,
    (mirrorθ_mem_wedgeS_iff K t).2 hpt⟩, fun ⟨s, hs, hps⟩ => ?_⟩
  refine ⟨ω - s, h₁ s hs, ?_⟩
  rw [← mirrorθ_mem_wedgeS_iff K (ω - s), sub_sub_cancel]
  exact hps

/-- `τ_{RK}(α(ω) + π/2 − φ) = τ_K(φ)` (angle sets `Θ'` and `Θ`) when `Θ' = ω − Θ`. -/
theorem t1122_tauθ_mirrorθ (h₁ : ∀ s ∈ Θ, ω - s ∈ Θ') (h₂ : ∀ s ∈ Θ', ω - s ∈ Θ)
    (K : Set ℝ²) (φ : ℝ) :
    tauθ θ ω Θ' (mirrorθ θ ω '' K) (al θ ω + π / 2 - φ) = tauθ θ ω Θ K φ := by
  unfold tauθ
  rw [t1122_polyNicheθ_mirrorθ h₁ h₂, line_mirrorθ, frontier_mirrorθ,
    ← image_inter injective_mirrorθ, ← image_inter injective_mirrorθ, hausdorff_mirrorθ,
    hausdorff_mirrorθ]
  by_cases hp : φ ∈ pinnedθ θ ω
  · rw [if_pos ((pinned_reflect φ).2 hp), if_pos hp, edgeLength_mirrorθ,
      show al θ ω + π / 2 - (al θ ω + π / 2 - φ + π) = φ - π by ring,
      ← edgeLength_add_two_pi K (φ - π), show φ - π + 2 * π = φ + π by ring]
  · rw [if_neg (fun h => hp ((pinned_reflect φ).1 h)), if_neg hp]

/-- `d_{RK}(α(ω) + π/2 − φ) = d_K(φ)` (angle sets `Θ'` and `Θ`) when `Θ' = ω − Θ`. -/
theorem t1122_defectθ_mirrorθ (h₁ : ∀ s ∈ Θ, ω - s ∈ Θ') (h₂ : ∀ s ∈ Θ', ω - s ∈ Θ)
    (K : Set ℝ²) (φ : ℝ) :
    defectθ θ ω Θ' (mirrorθ θ ω '' K) (al θ ω + π / 2 - φ) = defectθ θ ω Θ K φ := by
  rw [defectθ, defectθ, t1122_tauθ_mirrorθ h₁ h₂, edgeLength_mirrorθ, refl_refl]

/-- The reflection `φ ↦ α(ω) + π/2 − φ` maps `Θ⋄` into `Θ'⋄` when `ω − Θ ⊆ Θ'`. -/
theorem t1122_diamond_reflect (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ') {φ : ℝ}
    (hφ : φ ∈ diamondθFin θ ω Θ) : al θ ω + π / 2 - φ ∈ diamondθFin θ ω Θ' := by
  rcases mem_diamondθFin_iff.1 hφ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hf
  · refine mem_diamondθFin_iff.2 (Or.inr (Or.inl ⟨ω - t, hΘ t ht, ?_⟩))
    simp only [al, be]; ring
  · refine mem_diamondθFin_iff.2 (Or.inl ⟨ω - t, hΘ t ht, ?_⟩)
    simp only [al, be]; ring
  · refine mem_diamondθFin_of_fan ?_
    rcases mem_fanθFin.1 hf with rfl | rfl
    · exact mem_fanθFin.2 (Or.inr (by ring))
    · exact mem_fanθFin.2 (Or.inl (by ring))

/-- Reflection preserves the total positive defect: `E_{Θ'}(RK) = E_Θ(K)` when `Θ' = ω − Θ`. -/
theorem t1122_totalDefectθ_mirrorθ (h₁ : ∀ s ∈ Θ, ω - s ∈ Θ') (h₂ : ∀ s ∈ Θ', ω - s ∈ Θ)
    (K : Set ℝ²) :
    totalDefectθ θ ω Θ' (mirrorθ θ ω '' K) = totalDefectθ θ ω Θ K := by
  unfold totalDefectθ
  refine Finset.sum_nbij' (fun φ => al θ ω + π / 2 - φ) (fun φ => al θ ω + π / 2 - φ)
    (fun φ hφ => t1122_diamond_reflect h₂ hφ) (fun φ hφ => t1122_diamond_reflect h₁ hφ)
    (fun φ _ => refl_refl θ ω φ) (fun φ _ => refl_refl θ ω φ) fun φ _ => ?_
  rw [← t1122_defectθ_mirrorθ h₁ h₂ K, refl_refl]

end Mirror

/-! ### The segment form for limits of polygon caps with arbitrary angle sets -/

/-- **Theorem 11.2.2**, limits, in segment form: if the ω-cap `K` is the Hausdorff limit of
polygon caps `K_i` with angle sets `Θ_i` and `E_{Θ_i}(K_i) → 0`, and `0 ≤ g ≤ w_K(t)` for all
`t ∈ (0, ω)`, then the top edge contains `C − (g, 0)`. (The argument of
`IsDefectLimit.mem_top_segment`, for arbitrary angle sets.) -/
theorem t1122_mem_top_segment_of_approx (hs : Setup θ ω) (hlt : ω < θ) (hcap : IsCapθ θ ω K)
    {Θs : ℕ → Finset ℝ} {Ks : ℕ → Set ℝ²} (hΘ : ∀ i, IsAngleSet ω (Θs i))
    (hpoly : ∀ i, IsPolyCapθ θ ω (Θs i) (Ks i))
    (hlim : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0))
    (hE : Tendsto (fun i => totalDefectθ θ ω (Θs i) (Ks i)) atTop (𝓝 0)) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) : pt (tan ((θ - ω) / 2) - g) 1 ∈ K := by
  have hP : ∀ i, PolySetupθ θ ω (Θs i) := fun i => ⟨hs, hΘ i⟩
  have hsθ := hs.sin_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hgR : g ≤ cornerR θ K 0 := hcap.le_cornerR_of_le_gapWθ hs hlt hg
  set L : ℝ := 1 / sin θ + 1 / sin (θ - ω) with hL
  have hL0 : 0 < L := by positivity
  have key : ∀ g' : ℝ, 0 ≤ g' → g' < g → pt (tan ((θ - ω) / 2) - g') 1 ∈ K := by
    intro g' hg'0 hg'
    refine Sofa.mem_of_eventually_mem hcap.isCompact hcap.nonempty
      (fun i => (hpoly i).1.isCompact) (fun i => (hpoly i).1.nonempty) hlim ?_
    have hc : Tendsto (fun i => L * Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) := by
      simpa using hlim.const_mul L
    filter_upwards [hc.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (g - g') / 2)),
      hE.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (g - g') / 2))] with i hi hEi
    have hKi := (hpoly i).1
    have hd0 : 0 ≤ Metric.hausdorffDist (Ks i) K := Metric.hausdorffDist_nonneg
    refine IsPolyCapθ.mem_top_segment_of_defect (hP i) hlt (hpoly i) hg'0 ?_ ?_
    · have e : cornerR θ (Ks i) 0 - cornerR θ K 0 =
          (supportFn (Ks i) (al θ 0) - supportFn K (al θ 0)) / sin θ := by
        simp only [cornerR_zero]; field_simp
      have hq : |(supportFn (Ks i) (al θ 0) - supportFn K (al θ 0)) / sin θ| ≤
          Metric.hausdorffDist (Ks i) K / sin θ := by
        rw [abs_div, abs_of_pos hsθ]
        exact div_le_div_of_nonneg_right (abs_supportFn_sub_le_hausdorffDist hKi.isCompact
          hcap.isCompact hKi.nonempty hcap.nonempty _) hsθ.le
      have hq' := (abs_le.1 hq).1
      have hle : Metric.hausdorffDist (Ks i) K / sin θ ≤ L * Metric.hausdorffDist (Ks i) K := by
        rw [hL, add_mul, div_eq_mul_one_div, mul_comm]
        have : 0 ≤ 1 / sin (θ - ω) * Metric.hausdorffDist (Ks i) K := by positivity
        linarith
      linarith
    · intro t ht
      have ht' := (hP i).mem_Θ ht
      have h1 := (abs_le.1 (abs_gapWθ_sub_le hs hlt hKi.isCompact hcap.isCompact hKi.nonempty
        hcap.nonempty ⟨ht'.1.le, ht'.2.le⟩)).1
      have h2 := hg t ht'
      linarith
  rcases eq_or_lt_of_le hg0 with h0 | h0
  · rw [← h0, sub_zero, pt_tan_one_eq_topC]; exact topC_mem hs hcap hlt
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => g - g * (1 / ((m : ℝ) + 1))) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.sub (h1.const_mul g)
  have htend : Tendsto (fun m : ℕ => pt (tan ((θ - ω) / 2) - (g - g * (1 / ((m : ℝ) + 1)))) 1)
      atTop (𝓝 (pt (tan ((θ - ω) / 2) - g) 1)) :=
    ((continuous_pt_sub_one _).tendsto g).comp h2
  refine hcap.isCompact.isClosed.mem_of_tendsto htend ?_
  filter_upwards with m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))]
  have hmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact key _ (by nlinarith) (by nlinarith)

/-! ### From the segment form to the `σ`-form -/

/-- Two points of the edge `e_K(t)` are at most `σ_K({t}) = |e_K(t)|` apart along `v_t`. -/
theorem t1122_inner_v_sub_le_edgeLength (hK : IsCompact K) {t : ℝ} {p q : ℝ²}
    (hp : p ∈ edge K t) (hq : q ∈ edge K t) : ⟪p, v t⟫ - ⟪q, v t⟫ ≤ edgeLength K t := by
  have h1 := inner_v_le_edgeMax hK hp
  have h2 := edgeMin_le_inner_v hK hq
  rw [edgeLength]
  linarith

/-- If the top edge contains `C − (g, 0)` for every `0 ≤ g ≤ w°_K`, then
`σ_K({π/2}) ≥ w°_K`. -/
theorem t1122_sigma_top_of_segment (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hseg : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) →
      pt (tan ((θ - ω) / 2) - g) 1 ∈ K) :
    ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} := by
  have hc := hK.isCompact
  have hne := hK.nonempty
  rw [sigmaK_singleton hc hne]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt (gapWInfθ θ ω K) 0 with h0 | h0
  · exact h0.trans (edgeLength_nonneg hc hne _)
  set g := gapWInfθ θ ω K
  have hq := hseg g h0.le fun t ht => gapWInfθ_le hs hlt hc hne ht
  have hC := topC_mem hs hK hlt
  rw [← pt_tan_one_eq_topC] at hC
  have hedge : ∀ x : ℝ, pt x 1 ∈ K → pt x 1 ∈ edge K (π / 2) := fun x hx =>
    ⟨hx, by
      show ⟪pt x 1, u (π / 2)⟫ = supportFn K (π / 2)
      rw [inner_u_pi_div_two, hK.supp_top, pt_one]⟩
  have key := t1122_inner_v_sub_le_edgeLength hc (hedge _ hq) (hedge _ hC)
  have hv : ∀ x : ℝ, ⟪pt x 1, v (π / 2)⟫ = -x := fun x => by
    rw [inner_eq]
    simp only [pt_zero, pt_one, v_coord_zero, v_coord_one, sin_pi_div_two, cos_pi_div_two]
    ring
  rw [hv, hv] at key
  linarith

/-! ### Theorem 11.2.2 -/

/-- **Theorem 11.2.2**, limits: for `0 < ω < θ ≤ π/2`, an ω-cap `K` that is the Hausdorff limit of
polygon ω-caps `K_i` with (arbitrary) angle sets `Θ_i` and `E_{Θ_i}(K_i) → 0` satisfies
`σ_K({π/2}) ≥ w°_K` and `σ_K({π/2 − ε}) ≥ z°_K`. -/
theorem theorem1122_lim (hs : Setup θ ω) (hlt : ω < θ) (hcap : IsCapθ θ ω K)
    {Θs : ℕ → Finset ℝ} {Ks : ℕ → Set ℝ²} (hΘ : ∀ i, IsAngleSet ω (Θs i))
    (hpoly : ∀ i, IsPolyCapθ θ ω (Θs i) (Ks i))
    (hlim : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0))
    (hE : Tendsto (fun i => totalDefectθ θ ω (Θs i) (Ks i)) atTop (𝓝 0)) :
    ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
      ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)} := by
  refine ⟨t1122_sigma_top_of_segment hs hlt hcap fun g hg0 hg =>
    t1122_mem_top_segment_of_approx hs hlt hcap hΘ hpoly hlim hE hg0 hg, ?_⟩
  -- the reflected sequence
  have hW := t1122_sigma_top_of_segment hs hlt hcap.image_mirrorθ fun g hg0 hg =>
    t1122_mem_top_segment_of_approx (Θs := fun i => t1122ReflAngles ω (Θs i))
      (Ks := fun i => mirrorθ θ ω '' Ks i) hs hlt hcap.image_mirrorθ
      (fun i => t1122_isAngleSet_reflAngles (hΘ i))
      (fun i => t1122_isPolyCapθ_mirrorθ (fun s hs => t1122_mem_reflAngles hs) (hpoly i))
      (by
        have hiso : Isometry (mirrorθ θ ω) := by
          rw [mirrorθ, ← coe_mirrorL]; exact (mirrorL _).isometry
        simpa only [Metric.hausdorffDist_image hiso] using hlim)
      (by
        simpa only [t1122_totalDefectθ_mirrorθ (fun s hs => t1122_mem_reflAngles hs)
          (fun s hs => t1122_reflAngles_mem hs)] using hE)
      hg0 hg
  rw [← gapZInfθ_eq_gapWInfθ_mirror, sigmaK_singleton hcap.image_mirrorθ.isCompact
    hcap.image_mirrorθ.nonempty, edgeLength_mirrorθ] at hW
  rw [sigmaK_singleton hcap.isCompact hcap.nonempty]
  convert hW using 3
  simp only [al]; ring

/-- **Theorem 11.2.2** for maximum polygon caps: for `0 < ω < θ ≤ π/2` and every angle set `Θ`
(a nonempty finite subset of `(0, ω)`), every maximum polygon cap `K` with angle set `Θ`
satisfies `σ_K({π/2}) ≥ w°_K` and `σ_K({π/2 − ε}) ≥ z°_K`. -/
theorem theorem1122_maxPoly (hs : Setup θ ω) (hlt : ω < θ) {Θ : Finset ℝ}
    (hΘ : IsAngleSet ω Θ) (hK : IsMaxPolyCapθ θ ω Θ K) :
    ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
      ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)} := by
  have hE : totalDefectθ θ ω Θ K = 0 := (hK.isBalancedθ ⟨hs, hΘ⟩).totalDefectθ_eq_zero
  refine theorem1122_lim hs hlt hK.1.1 (Θs := fun _ => Θ) (Ks := fun _ => K) (fun _ => hΘ)
    (fun _ => hK.1) ?_ ?_
  · simp only [Metric.hausdorffDist_self_zero]; exact tendsto_const_nhds
  · simp only [hE]; exact tendsto_const_nhds

/-- **Theorem 11.2.2**, limits, for the repository's defect limits (`IsDefectLimit`: dyadic
meshes `Θ_{n_i}`), a special case of `theorem1122_lim`. -/
theorem theorem1122_defectLimit (hs : Setup θ ω) (hlt : ω < θ) (hK : IsDefectLimit θ ω K) :
    ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
      ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)} := by
  obtain ⟨n, Ks, -, hn, hpoly, hlim, hE⟩ := hK.approx
  exact theorem1122_lim hs hlt hK.isCap (fun i => uniformAngles_isAngleSet hs.ω_pos (hn i).1)
    hpoly hlim hE

/-- **Theorem 11.2.2** for balanced maximum caps: for `0 < ω < θ ≤ π/2` every balanced maximum
ω-cap `K` satisfies `σ_K({π/2}) ≥ w°_K` and `σ_K({π/2 − ε}) ≥ z°_K`. -/
theorem theorem1122_balanced (hs : Setup θ ω) (hlt : ω < θ) (hK : IsBalancedMaxCapθ θ ω K) :
    ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
      ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)} :=
  theorem1122_defectLimit hs hlt (hK.isDefectLimit thm654 hs)

/-- **Theorem 11.2.2**, all three clauses together, for `0 < ω < θ ≤ π/2`. -/
theorem theorem1122 (hs : Setup θ ω) (hlt : ω < θ) :
    (∀ (Θ : Finset ℝ) (K : Set ℝ²), IsAngleSet ω Θ → IsMaxPolyCapθ θ ω Θ K →
      ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
        ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)}) ∧
    (∀ K : Set ℝ², IsBalancedMaxCapθ θ ω K →
      ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
        ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)}) ∧
    (∀ (K : Set ℝ²) (Θs : ℕ → Finset ℝ) (Ks : ℕ → Set ℝ²), IsCapθ θ ω K →
      (∀ i, IsAngleSet ω (Θs i)) → (∀ i, IsPolyCapθ θ ω (Θs i) (Ks i)) →
      Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) →
      Tendsto (fun i => totalDefectθ θ ω (Θs i) (Ks i)) atTop (𝓝 0) →
      ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2} ∧
        ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)}) :=
  ⟨fun _ _ hΘ hK => theorem1122_maxPoly hs hlt hΘ hK,
    fun _ hK => theorem1122_balanced hs hlt hK,
    fun _ _ _ hcap hΘ hpoly hlim hE => theorem1122_lim hs hlt hcap hΘ hpoly hlim hE⟩

/-! ### Theorem 11.2.3 without the side-length hypotheses -/

/-- **Theorem 11.2.3** (Corner lemma) for limits of polygon caps with `E_{Θ_i}(K_i) → 0`: the
side-length bounds are supplied by Theorem 11.2.2 (`theorem1122_lim`). -/
theorem theorem1123_lim (hs : Setup θ ω) (hlt : ω < θ) (hcap : IsCapθ θ ω K)
    {Θs : ℕ → Finset ℝ} {Ks : ℕ → Set ℝ²} (hΘ : ∀ i, IsAngleSet ω (Θs i))
    (hpoly : ∀ i, IsPolyCapθ θ ω (Θs i) (Ks i))
    (hlim : Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0))
    (hE : Tendsto (fun i => totalDefectθ θ ω (Θs i) (Ks i)) atTop (𝓝 0))
    {m : ℝ} (hA : m ≤ areaθ θ ω K) (hm2 : 2 / sin θ ≤ m) (hm : 2 < m) :
    (∃ t ∈ Ioo 0 ω, cornerTri θ ω ⊆ wedgeS θ K t) ∧
    (∀ ε' ∈ Icc 0 (θ - ω), ∀ p ∈ K \ nicheθ θ ω K, ∀ q ∈ K \ nicheθ θ ω K,
      ⟪p, u (π / 2 - ε')⟫ - ⟪q, u (π / 2 - ε')⟫ ≤ 1) ∧
    (nicheθ θ ω K ⊆ K → IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) ∧
      (volume (rot (θ - ω) '' (K \ nicheθ θ ω K))).toReal = areaθ θ ω K) :=
  have h := theorem1122_lim hs hlt hcap hΘ hpoly hlim hE
  theorem1123 hs hlt hcap h.1 h.2 hA hm2 hm

/-- **Theorem 11.2.3** (Corner lemma) for maximum polygon caps with an arbitrary angle set. -/
theorem theorem1123_maxPoly (hs : Setup θ ω) (hlt : ω < θ) {Θ : Finset ℝ}
    (hΘ : IsAngleSet ω Θ) (hK : IsMaxPolyCapθ θ ω Θ K)
    {m : ℝ} (hA : m ≤ areaθ θ ω K) (hm2 : 2 / sin θ ≤ m) (hm : 2 < m) :
    (∃ t ∈ Ioo 0 ω, cornerTri θ ω ⊆ wedgeS θ K t) ∧
    (∀ ε' ∈ Icc 0 (θ - ω), ∀ p ∈ K \ nicheθ θ ω K, ∀ q ∈ K \ nicheθ θ ω K,
      ⟪p, u (π / 2 - ε')⟫ - ⟪q, u (π / 2 - ε')⟫ ≤ 1) ∧
    (nicheθ θ ω K ⊆ K → IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) ∧
      (volume (rot (θ - ω) '' (K \ nicheθ θ ω K))).toReal = areaθ θ ω K) :=
  have h := theorem1122_maxPoly hs hlt hΘ hK
  theorem1123 hs hlt hK.1.1 h.1 h.2 hA hm2 hm

/-- **Theorem 11.2.3** (Corner lemma) for defect limits (`IsDefectLimit`). -/
theorem theorem1123_defectLimit (hs : Setup θ ω) (hlt : ω < θ) (hK : IsDefectLimit θ ω K)
    {m : ℝ} (hA : m ≤ areaθ θ ω K) (hm2 : 2 / sin θ ≤ m) (hm : 2 < m) :
    (∃ t ∈ Ioo 0 ω, cornerTri θ ω ⊆ wedgeS θ K t) ∧
    (∀ ε' ∈ Icc 0 (θ - ω), ∀ p ∈ K \ nicheθ θ ω K, ∀ q ∈ K \ nicheθ θ ω K,
      ⟪p, u (π / 2 - ε')⟫ - ⟪q, u (π / 2 - ε')⟫ ≤ 1) ∧
    (nicheθ θ ω K ⊆ K → IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) ∧
      (volume (rot (θ - ω) '' (K \ nicheθ θ ω K))).toReal = areaθ θ ω K) :=
  have h := theorem1122_defectLimit hs hlt hK
  theorem1123 hs hlt hK.isCap h.1 h.2 hA hm2 hm

/-- **Theorem 11.2.3** (Corner lemma) for balanced maximum caps, with a general threshold `m`
(the case `m = H(θ)` is `Acute.cornerStep`). -/
theorem theorem1123_balanced (hs : Setup θ ω) (hlt : ω < θ) (hK : IsBalancedMaxCapθ θ ω K)
    {m : ℝ} (hA : m ≤ areaθ θ ω K) (hm2 : 2 / sin θ ≤ m) (hm : 2 < m) :
    (∃ t ∈ Ioo 0 ω, cornerTri θ ω ⊆ wedgeS θ K t) ∧
    (∀ ε' ∈ Icc 0 (θ - ω), ∀ p ∈ K \ nicheθ θ ω K, ∀ q ∈ K \ nicheθ θ ω K,
      ⟪p, u (π / 2 - ε')⟫ - ⟪q, u (π / 2 - ε')⟫ ≤ 1) ∧
    (nicheθ θ ω K ⊆ K → IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) ∧
      (volume (rot (θ - ω) '' (K \ nicheθ θ ω K))).toReal = areaθ θ ω K) :=
  have h := theorem1122_balanced hs hlt hK
  theorem1123 hs hlt hK.1 h.1 h.2 hA hm2 hm

end AngledSofa.Paper
