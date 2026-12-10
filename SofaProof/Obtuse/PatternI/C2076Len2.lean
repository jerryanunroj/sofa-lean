import SofaProof.Obtuse.PatternI.C2076Len1

/-!
# The length–measure identity, part 2: the upper bound

`H¹(⋃_{ψ ∈ (a, b]} e_K(ψ)) ≤ σ_K((a, b])` for a convex body `K` (`hausdorffMeasure_normSet_le`).

The arc is the image of `[arcFn a, arcFn b]` under the arc-length parametrization
`γ(x) = v⁺(φ(x)) − (arcFn φ(x) − x) v_{φ(x)}`, `φ(x) = inf {φ ∈ [a, b] : x ≤ arcFn φ}`, which
runs along the edge `e(φ)` while `x` crosses the jump of `arcFn` at `φ`. The map `γ` is
`1`-Lipschitz because the chord is at most the arc (`norm_vtxM_sub_vtxP_le`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Filter Topology MeasureTheory Sofa
open scoped EuclideanGeometry RealInnerProductSpace ENNReal NNReal

variable {K : Set ℝ²}

/-- The set `{φ ∈ [a, b] : x ≤ arcFn φ}`. -/
def upSet (K : Set ℝ²) (a b x : ℝ) : Set ℝ := {φ ∈ Icc a b | x ≤ arcFn K φ}

/-- `φ(x) = inf {φ ∈ [a, b] : x ≤ arcFn φ}`. -/
def phiOf (K : Set ℝ²) (a b x : ℝ) : ℝ := sInf (upSet K a b x)

/-- The arc-length parametrization of the boundary arc with normals in `(a, b]`. -/
def gam (K : Set ℝ²) (a b x : ℝ) : ℝ² :=
  vtxP K (phiOf K a b x) - (arcFn K (phiOf K a b x) - x) • v (phiOf K a b x)

section
variable (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a ≤ b)
include hK hne hab

theorem b_mem_upSet {x : ℝ} (hx : x ≤ arcFn K b) : b ∈ upSet K a b x := ⟨⟨hab, le_rfl⟩, hx⟩

theorem bdd_upSet (x : ℝ) : BddBelow (upSet K a b x) := ⟨a, fun _ h => h.1.1⟩

theorem phiOf_mem {x : ℝ} (hx : x ≤ arcFn K b) : phiOf K a b x ∈ Icc a b :=
  ⟨le_csInf ⟨b, b_mem_upSet hK hne hab hx⟩ fun _ h => h.1.1,
    csInf_le (bdd_upSet hK hne hab x) (b_mem_upSet hK hne hab hx)⟩

/-- `x ≤ arcFn φ(x)` (right continuity of `arcFn`). -/
theorem le_arcFn_phiOf {x : ℝ} (hx : x ≤ arcFn K b) : x ≤ arcFn K (phiOf K a b x) := by
  set φ := phiOf K a b x
  have hφ := phiOf_mem hK hne hab hx
  rcases eq_or_lt_of_le hφ.2 with h | h
  · rw [show φ = b from h]; exact hx
  have hev : ∀ᶠ r in 𝓝[>] φ, x ≤ arcFn K r := by
    filter_upwards [Ioo_mem_nhdsGT h] with r hr
    obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt ⟨b, b_mem_upSet hK hne hab hx⟩ hr.1
    exact hy.2.trans (arcFn_mono hK hne hyr.le)
  exact ge_of_tendsto (tendsto_arcFn_nhdsGT hK hne φ) hev

/-- `arcFn r < x` for `a ≤ r < φ(x)`. -/
theorem arcFn_lt_of_lt_phiOf {x r : ℝ} (hx : x ≤ arcFn K b) (hr0 : a ≤ r)
    (hr : r < phiOf K a b x) : arcFn K r < x := by
  by_contra hn
  push Not at hn
  have hrb : r ≤ b := hr.le.trans (phiOf_mem hK hne hab hx).2
  exact absurd (csInf_le (bdd_upSet hK hne hab x) ⟨⟨hr0, hrb⟩, hn⟩) (not_le.2 hr)

/-- `arcFn φ(x) − |e(φ(x))| ≤ x` when `a < φ(x)`. -/
theorem arcFn_sub_le_of_phiOf {x : ℝ} (hx : x ≤ arcFn K b) (ha : a < phiOf K a b x) :
    arcFn K (phiOf K a b x) - edgeLength K (phiOf K a b x) ≤ x := by
  refine le_of_tendsto (tendsto_arcFn_nhdsLT hK hne _) ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with r hr
  exact (arcFn_lt_of_lt_phiOf hK hne hab hx hr.1.le hr.2).le

theorem phiOf_mono {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ arcFn K b) :
    phiOf K a b x ≤ phiOf K a b y :=
  csInf_le_csInf (bdd_upSet hK hne hab x) ⟨b, b_mem_upSet hK hne hab hy⟩
    fun _ h => ⟨h.1, hxy.trans h.2⟩

/-- The key estimate: `‖γ(y) − γ(x)‖ ≤ y − x` for `x ≤ y ≤ arcFn b`. -/
theorem norm_gam_sub_le {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ arcFn K b) :
    ‖gam K a b y - gam K a b x‖ ≤ y - x := by
  have hx : x ≤ arcFn K b := hxy.trans hy
  set φ₁ := phiOf K a b x with hφ₁
  set φ₂ := phiOf K a b y with hφ₂
  have h12 : φ₁ ≤ φ₂ := phiOf_mono hK hne hab hxy hy
  have hm1 := phiOf_mem hK hne hab hx
  have hf1 := le_arcFn_phiOf hK hne hab hx
  rcases eq_or_lt_of_le h12 with he | hlt
  · have e : gam K a b y - gam K a b x = (y - x) • v φ₁ := by
      unfold gam; rw [← hφ₁, ← hφ₂, ← he]; module
    rw [e, norm_smul, norm_v, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  · have hc2 := arcFn_sub_le_of_phiOf hK hne hab hy (lt_of_le_of_lt hm1.1 hlt)
    have hch := norm_vtxM_sub_vtxP_le hK hne hlt
    have e : gam K a b y - gam K a b x = (vtxM K φ₂ - vtxP K φ₁) +
        (y - (arcFn K φ₂ - edgeLength K φ₂)) • v φ₂ + (arcFn K φ₁ - x) • v φ₁ := by
      unfold gam
      rw [← hφ₁, ← hφ₂]
      have hv := vtxP_sub_vtxM K φ₂
      rw [sub_eq_iff_eq_add] at hv
      rw [hv]
      module
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_v, norm_v, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem lipschitzOn_gam : LipschitzOnWith 1 (gam K a b) (Icc (arcFn K a) (arcFn K b)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [norm_sub_rev, abs_of_nonpos (by linarith)]
    linarith [norm_gam_sub_le hK hne hab h hy.2]
  · rw [abs_of_nonneg (by linarith)]
    exact norm_gam_sub_le hK hne hab h hx.2

/-- The arc is covered by `γ([arcFn a, arcFn b])`. -/
theorem normSet_subset_image (hcv : Convex ℝ K) :
    normSet K (Ioc a b) ⊆ gam K a b '' Icc (arcFn K a) (arcFn K b) := by
  intro p hp
  obtain ⟨ψ, hψ, hpe⟩ := mem_normSet.1 hp
  rw [edge_eq_segment hK hne hcv] at hpe
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hpe
  set ℓ := edgeLength K ψ
  have hℓ : 0 ≤ ℓ := edgeLength_nonneg hK hne ψ
  have hpv : α • vtxM K ψ + β • vtxP K ψ = vtxP K ψ - (α * ℓ) • v ψ := by
    have hv := vtxP_sub_vtxM K ψ
    rw [sub_eq_iff_eq_add] at hv
    rw [hv, show β = 1 - α by linarith]; module
  have hlo := arcFn_sub_edgeLength_ge hK hne hψ.1
  have hα1 : α ≤ 1 := by linarith
  set x := arcFn K ψ - α * ℓ
  have hxlo : arcFn K ψ - ℓ ≤ x := by
    simp only [x]; nlinarith
  have hxhi : x ≤ arcFn K ψ := by simp only [x]; nlinarith
  have hxb : x ≤ arcFn K b := hxhi.trans (arcFn_mono hK hne hψ.2)
  refine ⟨x, ⟨hlo.trans hxlo, hxb⟩, ?_⟩
  have hψS : ψ ∈ upSet K a b x := ⟨⟨hψ.1.le, hψ.2⟩, hxhi⟩
  have hle : phiOf K a b x ≤ ψ := csInf_le (bdd_upSet hK hne hab x) hψS
  rw [hpv]
  rcases eq_or_lt_of_le hle with he | hlt
  · unfold gam; rw [he, show arcFn K ψ - x = α * ℓ by simp only [x]; ring]
  · -- `φ(x) < ψ`: then `arcFn` is flat on `[φ(x), ψ)` and `p = v⁻(ψ) = v⁺(φ(x))`
    have h1 := le_arcFn_phiOf hK hne hab hxb
    have h2 := arcFn_sub_edgeLength_ge hK hne hlt
    have hfx : arcFn K (phiOf K a b x) = x := by linarith
    have hαℓ : α * ℓ = ℓ := by simp only [x] at hxlo h2 hfx; linarith
    have hch := norm_vtxM_sub_vtxP_le hK hne hlt
    have h0 : ‖vtxM K ψ - vtxP K (phiOf K a b x)‖ ≤ 0 := by
      have : arcFn K ψ - ℓ = x := by simp only [x]; linarith
      linarith
    have hv0 : vtxP K (phiOf K a b x) = vtxM K ψ :=
      (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
    unfold gam
    rw [hfx, sub_self, zero_smul, sub_zero, hv0, hαℓ]
    have hv := vtxP_sub_vtxM K ψ
    rw [← hv]; abel

/-- **The upper bound**: `H¹(⋃_{ψ ∈ (a, b]} e_K(ψ)) ≤ σ_K((a, b])`. -/
theorem hausdorffMeasure_normSet_le (hcv : Convex ℝ K) :
    Measure.hausdorffMeasure 1 (normSet K (Ioc a b)) ≤ sigmaK K (Ioc a b) := by
  calc Measure.hausdorffMeasure 1 (normSet K (Ioc a b))
      ≤ Measure.hausdorffMeasure 1 (gam K a b '' Icc (arcFn K a) (arcFn K b)) :=
        measure_mono (normSet_subset_image hK hne hab hcv)
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) *
          Measure.hausdorffMeasure 1 (Icc (arcFn K a) (arcFn K b)) :=
        (lipschitzOn_gam hK hne hab).hausdorffMeasure_image_le zero_le_one
    _ = sigmaK K (Ioc a b) := by
        rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real, Real.volume_Icc,
          sigmaK_Ioc hK hne]

end

end AngledSofa.Obtuse.PatternI.C2076
