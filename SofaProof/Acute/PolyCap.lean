import SofaProof.Acute.Cap
import Sofa.PolyGraph

/-!
# Polygon caps, maximum polygon caps, defects and balanced maximum caps (Chapter 6)

## Main definitions

* `diamondθ θ ω Θ = Θ⋄ = α(Θ) ∪ β(Θ) ∪ Φ`, `Φ = {α(ω), π/2}` (Section 6.2), and its `Finset`
  form `diamondθFin`; `polyCapAnglesθ = Θ⋄ ∪ {α(ω) + π, 3π/2}`.
* `IsPolyCapθ θ ω Θ K`: a polygon cap with angle set `Θ` (Section 6.2, the class `K_Θ`).
* `polyCapθ`, `polyNicheθ`, `polyAreaθ`: `C_Θ(K)`, `N_Θ(K)`, `A_Θ(K)` (Section 6.2).
* `topC θ ω = C = (tan(ε/2), 1)` and `IsMaxPolyCapθ` (Definition 6.3.1).
* `tauθ`, `defectθ`, `totalDefectθ`, `IsBalancedθ`: `τ_K` (Definition 6.4.2, in the form of
  Lemma 6.4.3, see below), `d_K`, `E_Θ(K)` (Lemma 6.5.1) and balanced polygon caps
  (Definition 6.4.2).
* `IsBalancedMaxCapθ θ ω K`: a balanced maximum ω-cap (Definition 6.6.1).
* `IsDefectLimit θ ω K`: the hypotheses of Proposition 7.3.2: an ω-cap that is a Hausdorff limit
  of polygon ω-caps on refining dyadic meshes with total defect tending to zero.

## Design note on `τ_K`

Definition 6.4.2 defines `τ_K(φ)` as the length of the segments of the polyline `p_K` on the
inner line `ℓ(φ, h_K(φ) − 1)`; the polyline is built in Theorem 6.4.1. Instead of formalizing
the polyline, `tauθ` uses the two identities of Lemma 6.4.3 as the definition:
for `φ ∉ Φ`, `τ_K(φ) = H¹(∂N_Θ(K) ∩ ℓ(φ, h − 1))` (Lemma 6.4.3(1)), and for `φ ∈ Φ`,
`τ_K(φ) = σ_K({φ + π}) − H¹(N_Θ(K) ∩ ℓ_φ)` (Lemma 6.4.3(2)), where `ℓ_φ = ℓ(φ, 0)` is a side of
`Υ`. Proving that these agree with the polyline lengths is part of Lemma 6.4.3 (track T2).
`σ_K({φ})` is written `edgeLength K φ` (equal by sofa-formal's `sigmaK_singleton`).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## Definitions -/

/-- `Θ⋄ = α(Θ) ∪ β(Θ) ∪ {α(ω), π/2}` (Section 6.2). -/
def diamondθ (θ ω : ℝ) (Θ : Finset ℝ) : Set ℝ :=
  al θ '' (Θ : Set ℝ) ∪ be '' (Θ : Set ℝ) ∪ {al θ ω, π / 2}

/-- `Θ⋄` as a `Finset`. -/
def diamondθFin (θ ω : ℝ) (Θ : Finset ℝ) : Finset ℝ :=
  Θ.image (al θ) ∪ Θ.image be ∪ {al θ ω, π / 2}

/-- The pinned normals `Φ = {α(ω), π/2}` (the fan sides, Section 6.4). -/
def pinnedθ (θ ω : ℝ) : Set ℝ := {al θ ω, π / 2}

/-- The admissible normals of a polygon cap: `Θ⋄ ∪ {α(ω) + π, 3π/2}`. -/
def polyCapAnglesθ (θ ω : ℝ) (Θ : Finset ℝ) : Set ℝ := diamondθ θ ω Θ ∪ {al θ ω + π, 3 * π / 2}

/-- A polygon cap with angle set `Θ` (Section 6.2): an ω-cap cut out by its supporting
half-planes with normals in `Θ⋄ ∪ {α(ω) + π, 3π/2}` (sofa-formal's `IsPolyCap`). -/
def IsPolyCapθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : Prop :=
  IsCapθ θ ω K ∧ K = ⋂ φ ∈ polyCapAnglesθ θ ω Θ, hpLe φ (supportFn K φ)

/-- `C_Θ(K) = P ∩ ⋂_{t ∈ Θ} Q⁺_K(t)` (Section 6.2). -/
def polyCapθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : Set ℝ² :=
  Pθ θ ω ∩ ⋂ t ∈ Θ, QplusSθ θ K t

/-- The polygon niche `N_Θ(K) = Υ ∩ ⋃_{t ∈ Θ} W_K(t)` (Section 6.2). -/
def polyNicheθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : Set ℝ² :=
  fanθ θ ω ∩ ⋃ t ∈ Θ, wedgeS θ K t

/-- The polygon area functional `A_Θ(K) = |C_Θ(K)| − |N_Θ(K)|` (Section 6.2). -/
def polyAreaθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : ℝ :=
  (volume (polyCapθ θ ω Θ K)).toReal - (volume (polyNicheθ θ ω Θ K)).toReal

/-- The corner `C = (tan(ε/2), 1)` of `P` (Definition 6.3.1), `ε = θ − ω`. -/
def topC (θ ω : ℝ) : ℝ² := !₂[tan ((θ - ω) / 2), 1]

/-- **Definition 6.3.1.** A maximum polygon cap: `K ∈ K_Θ` with `C ∈ K` maximizing `A_Θ` over
`K_Θ`. -/
def IsMaxPolyCapθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : Prop :=
  IsPolyCapθ θ ω Θ K ∧ topC θ ω ∈ K ∧
    ∀ K', IsPolyCapθ θ ω Θ K' → polyAreaθ θ ω Θ K' ≤ polyAreaθ θ ω Θ K

/-- **Definition 6.4.2** (in the form of Lemma 6.4.3; see the module docstring). `τ_K(φ)` for
`φ ∈ Θ⋄`: the length of the boundary of the polygon niche on the inner line
`ℓ(φ, h_K(φ) − 1)` for `φ ∉ Φ`, and `σ_K({φ + π})` minus the length of the niche on the side
`ℓ(φ, 0)` of `Υ` for `φ ∈ Φ`. -/
def tauθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) (φ : ℝ) : ℝ :=
  open Classical in
  if φ ∈ pinnedθ θ ω then
    edgeLength K (φ + π) -
      (Measure.hausdorffMeasure 1 (polyNicheθ θ ω Θ K ∩ line φ (supportFn K φ - 1))).toReal
  else
    (Measure.hausdorffMeasure 1
      (frontier (polyNicheθ θ ω Θ K) ∩ line φ (supportFn K φ - 1))).toReal

/-- **Lemma 6.5.1.** The defect `d_K(φ) = σ_K({φ}) − τ_K(φ)`. -/
def defectθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) (φ : ℝ) : ℝ :=
  edgeLength K φ - tauθ θ ω Θ K φ

/-- **Lemma 6.5.1.** The total positive defect `E_Θ(K) = Σ_{φ ∈ Θ⋄} d_K(φ)⁺`. -/
def totalDefectθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : ℝ :=
  ∑ φ ∈ diamondθFin θ ω Θ, max (defectθ θ ω Θ K φ) 0

/-- **Definition 6.4.2.** A polygon cap is balanced if `σ_K({φ}) = τ_K(φ)` for every
`φ ∈ Θ⋄`. -/
def IsBalancedθ (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : Prop :=
  ∀ φ ∈ diamondθFin θ ω Θ, edgeLength K φ = tauθ θ ω Θ K φ

/-- **Definition 6.6.1.** A balanced maximum ω-cap: a Hausdorff limit of maximum polygon caps
with angle sets `Θ_{n_i}`, `2 ≤ n_1 < n_2 < ⋯` powers of two. (As in sofa-formal, the limit is
also required to be an ω-cap; this is Lemma 6.6.2.) -/
def IsBalancedMaxCapθ (θ ω : ℝ) (K : Set ℝ²) : Prop :=
  IsCapθ θ ω K ∧ ∃ (n : ℕ → ℕ) (Ks : ℕ → Set ℝ²), StrictMono n ∧
    (∀ i, 1 < n i ∧ ∃ k : ℕ, n i = 2 ^ k) ∧
    (∀ i, IsMaxPolyCapθ θ ω (uniformAngles ω (n i)) (Ks i)) ∧
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0)

/-- **The hypotheses of Proposition 7.3.2.** An ω-cap `K` that is the Hausdorff limit of polygon
ω-caps `K_i` on refining dyadic meshes `Θ_{n_i}` with `E_{Θ_{n_i}}(K_i) → 0`. By Theorem 6.5.4
every balanced maximum cap is one (`Interfaces.IsBalancedMaxCapθ.isDefectLimit`). -/
structure IsDefectLimit (θ ω : ℝ) (K : Set ℝ²) : Prop where
  isCap : IsCapθ θ ω K
  approx : ∃ (n : ℕ → ℕ) (Ks : ℕ → Set ℝ²), StrictMono n ∧
    (∀ i, 1 < n i ∧ ∃ k : ℕ, n i = 2 ^ k) ∧
    (∀ i, IsPolyCapθ θ ω (uniformAngles ω (n i)) (Ks i)) ∧
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) ∧
    Tendsto (fun i => totalDefectθ θ ω (uniformAngles ω (n i)) (Ks i)) atTop (𝓝 0)

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

/-! ## Basic facts -/

theorem coe_diamondθFin (θ ω : ℝ) (Θ : Finset ℝ) :
    (diamondθFin θ ω Θ : Set ℝ) = diamondθ θ ω Θ := by
  simp [diamondθFin, diamondθ]

theorem mem_diamondθFin {φ : ℝ} : φ ∈ diamondθFin θ ω Θ ↔ φ ∈ diamondθ θ ω Θ := by
  rw [← coe_diamondθFin, Finset.mem_coe]

theorem pinnedθ_subset_diamondθ (θ ω : ℝ) (Θ : Finset ℝ) : pinnedθ θ ω ⊆ diamondθ θ ω Θ :=
  subset_union_right

/-- For an angle set `Θ ⊆ (0, ω)`, `Θ⋄ ⊆ J`. -/
theorem diamondθ_subset_capJ (hΘ : IsAngleSet ω Θ) (hω : 0 ≤ ω) :
    diamondθ θ ω Θ ⊆ capJ θ ω := by
  rintro φ ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hφ)
  · exact al_mem_capJ ⟨(hΘ.2 t ht).1.le, (hΘ.2 t ht).2.le⟩
  · exact be_mem_capJ ⟨(hΘ.2 t ht).1.le, (hΘ.2 t ht).2.le⟩
  · rcases hφ with rfl | hφ
    · exact al_mem_capJ ⟨hω, le_rfl⟩
    · rw [mem_singleton_iff] at hφ; subst hφ; exact pi_div_two_mem_capJ hω

theorem polyCapAnglesθ_subset_capN (hΘ : IsAngleSet ω Θ) (hω : 0 ≤ ω) :
    polyCapAnglesθ θ ω Θ ⊆ capN θ ω :=
  union_subset_union (diamondθ_subset_capJ hΘ hω) le_rfl

theorem IsPolyCapθ.isCapθ (h : IsPolyCapθ θ ω Θ K) : IsCapθ θ ω K := h.1

theorem IsMaxPolyCapθ.isPolyCapθ (h : IsMaxPolyCapθ θ ω Θ K) : IsPolyCapθ θ ω Θ K := h.1

theorem IsBalancedMaxCapθ.isCapθ (h : IsBalancedMaxCapθ θ ω K) : IsCapθ θ ω K := h.1

/-- A polygon cap is its own `C_Θ`: `K ⊆ C_Θ(K)` for every ω-cap. -/
theorem IsCapθ.subset_polyCapθ (hK : IsCapθ θ ω K) (Θ : Finset ℝ) : K ⊆ polyCapθ θ ω Θ K :=
  subset_inter hK.subset_Pθ (subset_iInter₂ fun _ _ =>
    subset_inter (subset_hpLe_supportFn hK.isCompact _) (subset_hpLe_supportFn hK.isCompact _))

/-- `N_Θ(K) ⊆ N(K)` for `Θ ⊆ (0, ω)`. -/
theorem polyNicheθ_subset_nicheθ (hΘ : IsAngleSet ω Θ) (K : Set ℝ²) :
    polyNicheθ θ ω Θ K ⊆ nicheθ θ ω K := by
  rintro p ⟨hp, hpU⟩
  refine ⟨hp, ?_⟩
  obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.1 hpU
  exact mem_iUnion₂.2 ⟨t, hΘ.2 t ht, hpt⟩

theorem defectθ_eq_sigmaK (hKc : IsCompact K) (hne : K.Nonempty) (φ : ℝ) :
    defectθ θ ω Θ K φ = (sigmaK K {φ}).toReal - tauθ θ ω Θ K φ := by
  rw [defectθ, sigmaK_singleton hKc hne,
    ENNReal.toReal_ofReal (edgeLength_nonneg hKc hne φ)]

theorem totalDefectθ_nonneg (θ ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) :
    0 ≤ totalDefectθ θ ω Θ K :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- A balanced polygon cap has zero total defect. -/
theorem IsBalancedθ.totalDefectθ_eq_zero (h : IsBalancedθ θ ω Θ K) :
    totalDefectθ θ ω Θ K = 0 :=
  Finset.sum_eq_zero fun φ hφ => by rw [defectθ, h φ hφ, sub_self, max_self]

/-- `C = (tan(ε/2), 1)` is `(0, 1)` for a full turn. -/
@[simp] theorem topC_self (θ : ℝ) : topC θ θ = !₂[0, 1] := by simp [topC]

theorem inner_topC_u_al (hθ : Setup θ ω) : ⟪topC θ ω, u (al θ ω)⟫ = 1 := by
  rw [inner_u_al]
  simp only [topC, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hε0 : 0 ≤ θ - ω := by linarith [hθ.ω_le]
  have hε1 : θ - ω < π := by linarith [hθ.θ_lt_pi, hθ.ω_pos]
  have := tan_half_mul_sin_add_cos' (θ := θ - ω)
  rcases hε0.lt_or_eq with h | h
  · simpa using this (Real.sin_pos_of_pos_of_lt_pi h hε1).ne'
  · rw [← h]; simp

theorem topC_mem_Pθ (hθ : Setup θ ω) : topC θ ω ∈ Pθ θ ω := by
  refine ⟨⟨by simp [topC], by simp [topC]⟩, ?_, ?_⟩ <;> simp [inner_topC_u_al hθ]

/-! ## Reduction to sofa-formal at `θ = π/2` -/

theorem diamondθ_pi_div_two (ω : ℝ) (Θ : Finset ℝ) :
    diamondθ (π / 2) ω Θ = diamondAngles ω Θ := by
  rw [diamondθ, diamondAngles, al_pi_div_two_eq, image_id]
  rfl

theorem diamondθFin_pi_div_two (ω : ℝ) (Θ : Finset ℝ) :
    diamondθFin (π / 2) ω Θ = diamondFin ω Θ := by
  rw [diamondθFin, diamondFin, al_pi_div_two_eq, Finset.image_id]
  rfl

theorem polyCapAnglesθ_pi_div_two (ω : ℝ) (Θ : Finset ℝ) :
    polyCapAnglesθ (π / 2) ω Θ = polyCapAngles ω Θ := by
  rw [polyCapAnglesθ, polyCapAngles, diamondθ_pi_div_two, al_pi_div_two]

theorem isPolyCapθ_pi_div_two_iff : IsPolyCapθ (π / 2) ω Θ K ↔ IsPolyCap ω Θ K := by
  rw [IsPolyCapθ, IsPolyCap, isCapθ_pi_div_two_iff, polyCapAnglesθ_pi_div_two]

theorem polyCapθ_pi_div_two (ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) :
    polyCapθ (π / 2) ω Θ K = polyCap ω Θ K := by
  simp only [polyCapθ, polyCap, Pθ_pi_div_two, QplusSθ_pi_div_two]

theorem polyNicheθ_pi_div_two (ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) :
    polyNicheθ (π / 2) ω Θ K = polyNiche ω Θ K := by
  simp only [polyNicheθ, polyNiche, fanθ_pi_div_two, wedgeS_pi_div_two]

theorem polyAreaθ_pi_div_two (ω : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) :
    polyAreaθ (π / 2) ω Θ K = polySofaArea ω Θ K := by
  rw [polyAreaθ, polySofaArea, polyCapθ_pi_div_two, polyNicheθ_pi_div_two]

/-- `tan((π/2 − ω)/2) = (1 − sin ω)/cos ω` for every `ω` (both sides are `0` where Lean's
division by zero applies). -/
theorem tan_half_pi_div_two_sub (ω : ℝ) : tan ((π / 2 - ω) / 2) = (1 - sin ω) / cos ω := by
  set y := (π / 2 - ω) / 2 with hy
  have hω : ω = π / 2 - 2 * y := by rw [hy]; ring
  have hs : sin ω = cos (2 * y) := by rw [hω, sin_pi_div_two_sub]
  have hc : cos ω = sin (2 * y) := by rw [hω, cos_pi_div_two_sub]
  rw [hs, hc, cos_two_mul', sin_two_mul, tan_eq_sin_div_cos]
  have h1 : 1 - (cos y ^ 2 - sin y ^ 2) = 2 * sin y ^ 2 := by
    nlinarith [sin_sq_add_cos_sq y]
  rw [h1]
  rcases eq_or_ne (sin y) 0 with hs0 | hs0
  · simp [hs0]
  rcases eq_or_ne (cos y) 0 with hc0 | hc0
  · simp [hc0]
  field_simp

theorem topC_pi_div_two (ω : ℝ) : topC (π / 2) ω = oω ω := by
  rw [topC, oω, tan_half_pi_div_two_sub]
  exact ext_two (by simp) (by simp)

theorem isMaxPolyCapθ_pi_div_two_iff : IsMaxPolyCapθ (π / 2) ω Θ K ↔ IsMaxPolyCap ω Θ K := by
  simp only [IsMaxPolyCapθ, IsMaxPolyCap, isPolyCapθ_pi_div_two_iff, topC_pi_div_two,
    polyAreaθ_pi_div_two]

theorem isBalancedMaxCapθ_pi_div_two_iff :
    IsBalancedMaxCapθ (π / 2) ω K ↔ IsBalancedMaxCap K ω := by
  simp only [IsBalancedMaxCapθ, IsBalancedMaxCap, isCapθ_pi_div_two_iff,
    isMaxPolyCapθ_pi_div_two_iff]

end AngledSofa.Acute
