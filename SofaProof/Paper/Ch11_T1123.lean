import SofaProof.Acute.RotationCorner
import SofaProof.Paper.Ch11_L1121

/-!
# Theorem 11.2.3 (Corner lemma), general form

This file states and proves **Theorem 11.2.3** of the paper for every `ω`-cap `K` with the two
side-length bounds of Theorem 11.2.2 and a general area threshold `m`, not only for balanced
maximum caps with `m = H(θ)` (that special case is `AngledSofa.Acute.cornerStep`).

## Statement (`theorem1123`)

Let `0 < ω < θ ≤ π/2` (`Setup θ ω` with `ω < θ`), so `0 < ε = θ − ω < θ ≤ π/2`, and let `K` be an
`ω`-cap (`IsCapθ θ ω K`) with
`σ_K({π/2}) ≥ w°_K` and `σ_K({π/2 − ε}) ≥ z°_K` (`gapWInfθ`, `gapZInfθ` from
`Ch11_L1121.lean`; the masses `σ_K` are `Sofa.sigmaK`). Suppose `A_ω(K) ≥ m`, `m ≥ 2 csc θ`
(written `2 / sin θ ≤ m`) and `m > 2`. Then

1. `Δ_ε = conv{O, A₁, A₂} ⊂ W_K(t)` for some `0 < t < ω` (`cornerTri`, `Acute.wedgeS`);
2. `K ∖ N_ω(K)` has width at most one along every `n_{ε'} = u(π/2 − ε')`, `0 ≤ ε' ≤ ε`, stated as:
   the projections of any two of its points onto `n_{ε'}` differ by at most one;
3. if also `N_ω(K) ⊆ K`, then `rot ε '' (K ∖ N_ω(K))` is a sofa rotating by exactly `θ` in
   standard position, of area `A_ω(K)`. In the repository's normalization of caps the
   translation of the printed statement is the identity.

## Proof outline

* `t1123_top_mem`, `t1123_mirror_top_mem`: the two side-length bounds put the segment
  `[C − (g, 0), C]` in `K` (resp. in `RK`) for `0 ≤ g ≤ w°_K` (resp. `z°_K`).
* `t1123_core`: Steps 1–4 for the normalization `(V_R(RK))₁ ≤ (V_R(K))₁`, through
  `IsCapθ.toReal_volume_le_areaA`, `IsCapθ.chord_le_gapWθ` and `corner_time`.
* `cornerT_subset_wedgeS`: the closed region `cornerT ⊇ Δ_ε` lies in the open wedge.
* The other normalization follows by the reflection `R` (`mirrorθ_mem_cornerT`,
  `mirrorθ_mem_wedgeS_iff`), and Step 5 is `width_bound` and `isStdSofa_rot_image`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ### Points of an edge -/

/-- If `C` is the end of the edge `e_K(t)` that is minimal in direction `v_t` and
`0 ≤ g ≤ |e_K(t)|`, then `C + g v_t ∈ K`. -/
theorem t1123_add_mem_of_min (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K) {t g : ℝ}
    {C : ℝ²} (hC : C ∈ K) (hCu : ⟪C, u t⟫ = supportFn K t)
    (hmin : ∀ p ∈ K, ⟪p, u t⟫ = supportFn K t → ⟪C, v t⟫ ≤ ⟪p, v t⟫) (hg0 : 0 ≤ g)
    (hg : g ≤ edgeLength K t) : C + g • v t ∈ K := by
  have hCe : C ∈ edge K t := ⟨hC, hCu⟩
  have hM := vtxM_mem_edge hK hne t
  have e1 : ⟪C, v t⟫ = edgeMin K t := le_antisymm
    (by have := hmin _ hM.1 hM.2; rwa [inner_vtxM_v] at this) (edgeMin_le_inner_v hK hCe)
  have hCM : C = vtxM K t := by
    rw [eq_of_mem_edge hCe, e1]; rfl
  have hPM := vtxP_sub_vtxM K t
  rcases eq_or_lt_of_le hg0 with h0 | hpos
  · rw [← h0, zero_smul, add_zero]; exact hC
  have hL : 0 < edgeLength K t := hpos.trans_le hg
  have hmem := hc.add_smul_sub_mem hM.1 (vtxP_mem hK hne t)
    (t := g / edgeLength K t) ⟨div_nonneg hg0 hL.le, (div_le_one hL).2 hg⟩
  rw [hPM, smul_smul, div_mul_cancel₀ _ hL.ne', ← hCM] at hmem
  exact hmem

/-- If `C` is the end of the edge `e_K(t)` that is maximal in direction `v_t` and
`0 ≤ g ≤ |e_K(t)|`, then `C − g v_t ∈ K`. -/
theorem t1123_sub_mem_of_max (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K) {t g : ℝ}
    {C : ℝ²} (hC : C ∈ K) (hCu : ⟪C, u t⟫ = supportFn K t)
    (hmax : ∀ p ∈ K, ⟪p, u t⟫ = supportFn K t → ⟪p, v t⟫ ≤ ⟪C, v t⟫) (hg0 : 0 ≤ g)
    (hg : g ≤ edgeLength K t) : C - g • v t ∈ K := by
  have hCe : C ∈ edge K t := ⟨hC, hCu⟩
  have hP := vtxP_mem_edge hK hne t
  have e1 : ⟪C, v t⟫ = edgeMax K t := le_antisymm (inner_v_le_edgeMax hK hCe)
    (by have := hmax _ hP.1 hP.2; rwa [inner_vtxP_v] at this)
  have hCP : C = vtxP K t := by
    rw [eq_of_mem_edge hCe, e1]; rfl
  have hPM := vtxP_sub_vtxM K t
  rcases eq_or_lt_of_le hg0 with h0 | hpos
  · rw [← h0, zero_smul, sub_zero]; exact hC
  have hL : 0 < edgeLength K t := hpos.trans_le hg
  have hmem := hc.add_smul_sub_mem (vtxP_mem hK hne t) (vtxM_mem hK hne t)
    (t := g / edgeLength K t) ⟨div_nonneg hg0 hL.le, (div_le_one hL).2 hg⟩
  have e : vtxM K t - vtxP K t = -(edgeLength K t • v t) := by rw [← hPM]; abel
  rw [e, smul_neg, smul_smul, div_mul_cancel₀ _ hL.ne', ← sub_eq_add_neg, ← hCP] at hmem
  exact hmem

/-! ### The two side-length bounds in segment form -/

/-- `σ_K({π/2}) ≥ w°_K` puts `C − (g, 0)` in `K` for `0 ≤ g ≤ w°_K`: the top edge ends at `C`. -/
theorem t1123_top_mem (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hW : ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2}) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : g ≤ gapWInfθ θ ω K) : pt (tan ((θ - ω) / 2) - g) 1 ∈ K := by
  have hpi := pi_gt_three
  have hc := hK.isCompact
  have hne := hK.nonempty
  have hL0 := edgeLength_nonneg hc hne (π / 2)
  rw [sigmaK_singleton hc hne] at hW
  have hgL : g ≤ edgeLength K (π / 2) :=
    (ENNReal.ofReal_le_ofReal_iff hL0).1 ((ENNReal.ofReal_le_ofReal hg).trans hW)
  have hε0 : 0 < θ - ω := by linarith
  have hεπ : θ - ω < π := by linarith [hs.θ_le, hs.ω_pos]
  have hsε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi hε0 hεπ
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) hεπ
  have hC := topC_mem hs hK hlt
  rw [← pt_tan_one_eq_topC] at hC
  have hmem := t1123_add_mem_of_min hc hne hK.convex hC (t := π / 2)
    (by rw [inner_u_pi_div_two, pt_one, hK.supp_top]) ?_ hg0 hgL
  · convert hmem using 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero,
        v_coord_zero, sin_pi_div_two]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one,
        v_coord_one, cos_pi_div_two]
      ring
  · intro p hp hp1
    rw [inner_u_pi_div_two, hK.supp_top] at hp1
    have h4 := (hK.subset_Pθ hp).2.2
    rw [inner_u_al, hp1] at h4
    have : p 0 ≤ tan ((θ - ω) / 2) := by
      by_contra hc'
      push Not at hc'
      nlinarith [cos_le_one (θ - ω)]
    rw [inner_eq, inner_eq]
    simp only [pt_zero, pt_one, v_coord_zero, v_coord_one, sin_pi_div_two, cos_pi_div_two]
    linarith

/-- `σ_K({π/2 − ε}) ≥ z°_K` puts `C − (g, 0)` in the reflected cap `RK` for `0 ≤ g ≤ z°_K`: the
edge of `K` with normal `n_ε` ends at `C`, and `R` maps it to the top edge of `RK`. -/
theorem t1123_mirror_top_mem (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hZ : ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)}) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : g ≤ gapZInfθ θ ω K) : pt (tan ((θ - ω) / 2) - g) 1 ∈ mirrorθ θ ω '' K := by
  have hpi := pi_gt_three
  have hc := hK.isCompact
  have hne := hK.nonempty
  have hal : π / 2 - (θ - ω) = al θ ω := by simp only [al]; ring
  rw [hal] at hZ
  have hL0 := edgeLength_nonneg hc hne (al θ ω)
  rw [sigmaK_singleton hc hne] at hZ
  have hgL : g ≤ edgeLength K (al θ ω) :=
    (ENNReal.ofReal_le_ofReal_iff hL0).1 ((ENNReal.ofReal_le_ofReal hg).trans hZ)
  have hε0 : 0 < θ - ω := by linarith
  have hεπ : θ - ω < π := by linarith [hs.θ_le, hs.ω_pos]
  have hsε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi hε0 hεπ
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) hεπ
  have hτc := tan_half_mul_one_add_cos hsε.ne'
  have hsc := sin_sq_add_cos_sq (θ - ω)
  have hC := topC_mem hs hK hlt
  rw [← pt_tan_one_eq_topC] at hC
  have hsal : sin (al θ ω) = cos (θ - ω) := by
    rw [show al θ ω = π / 2 - (θ - ω) by simp only [al]; ring, sin_pi_div_two_sub]
  have hcal : cos (al θ ω) = sin (θ - ω) := by
    rw [show al θ ω = π / 2 - (θ - ω) by simp only [al]; ring, cos_pi_div_two_sub]
  have hmem := t1123_sub_mem_of_max hc hne hK.convex hC (t := al θ ω)
    (by rw [inner_u_al, pt_zero, pt_one, hK.supp_end]; linarith) ?_ hg0 hgL
  · rw [mem_mirrorθ_image]
    convert hmem using 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [← inner_u_zero, inner_mirrorθ_u, inner_u_decomp]
      simp only [pt_zero, pt_one, sub_zero, cos_pi_sub, sin_pi_sub, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, v_coord_zero, hsal]
      linear_combination (-1 : ℝ) * hτc
    · simp only [Fin.mk_one]
      rw [← inner_u_pi_div_two, inner_mirrorθ_u, inner_u_decomp]
      rw [show π - (θ - ω) - π / 2 = π / 2 - (θ - ω) by ring, cos_pi_div_two_sub,
        sin_pi_div_two_sub]
      simp only [pt_zero, pt_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_coord_one,
        hcal]
      linear_combination hτs
  · intro p hp hp1
    rw [inner_u_al, hK.supp_end] at hp1
    have hp2 := (hK.subset_Pθ hp).1.2
    rw [inner_eq, inner_eq]
    simp only [pt_zero, pt_one, v_coord_zero, v_coord_one, hsal, hcal]
    have k1 : (p 0 * -cos (θ - ω) + p 1 * sin (θ - ω)) * sin (θ - ω) = p 1 - cos (θ - ω) := by
      linear_combination (-cos (θ - ω)) * hp1 + p 1 * hsc
    have k2 : (tan ((θ - ω) / 2) * -cos (θ - ω) + 1 * sin (θ - ω)) * sin (θ - ω) =
        1 - cos (θ - ω) := by
      linear_combination (-cos (θ - ω)) * hτs + hsc
    have key : (p 0 * -cos (θ - ω) + p 1 * sin (θ - ω)) * sin (θ - ω) ≤
        (tan ((θ - ω) / 2) * -cos (θ - ω) + 1 * sin (θ - ω)) * sin (θ - ω) := by
      rw [k1, k2]; linarith
    exact le_of_mul_le_mul_right key hsε

/-! ### The triangle `Δ_ε` -/

/-- `A₁ = (τ_ε, 0)`. -/
def cornerA1 (θ ω : ℝ) : ℝ² := pt (tan ((θ - ω) / 2)) 0

/-- `A₂ = C − n_ε = (τ_ε − sin ε, 1 − cos ε)`. -/
def cornerA2 (θ ω : ℝ) : ℝ² := pt (tan ((θ - ω) / 2) - sin (θ - ω)) (1 - cos (θ - ω))

/-- The triangle `Δ_ε = conv{O, A₁, A₂}` of the corner lemma. -/
def cornerTri (θ ω : ℝ) : Set ℝ² := convexHull ℝ {0, cornerA1 θ ω, cornerA2 θ ω}

/-- The closed region `y ≥ 0`, `p · n_ε ≥ 0`, `p · n_ε + y ≤ 1 − cos ε`, which contains `Δ_ε`. -/
def cornerT (θ ω : ℝ) : Set ℝ² :=
  {p | 0 ≤ p 1 ∧ 0 ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) ∧
    p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1 ≤ 1 - cos (θ - ω)}

theorem convex_cornerT (θ ω : ℝ) : Convex ℝ (cornerT θ ω) := by
  intro x hx y hy a b ha hb hab
  simp only [cornerT, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨by positivity, ?_, ?_⟩
  · have := add_nonneg (mul_nonneg ha x2) (mul_nonneg hb y2)
    linarith [show (a * x 0 + b * y 0) * sin (θ - ω) + (a * x 1 + b * y 1) * cos (θ - ω) =
      a * (x 0 * sin (θ - ω) + x 1 * cos (θ - ω)) + b * (y 0 * sin (θ - ω) + y 1 * cos (θ - ω))
      by ring]
  · have h1 := mul_le_mul_of_nonneg_left x3 ha
    have h2 := mul_le_mul_of_nonneg_left y3 hb
    have e : (a * x 0 + b * y 0) * sin (θ - ω) + (a * x 1 + b * y 1) * cos (θ - ω) +
        (a * x 1 + b * y 1) =
        a * (x 0 * sin (θ - ω) + x 1 * cos (θ - ω) + x 1) +
          b * (y 0 * sin (θ - ω) + y 1 * cos (θ - ω) + y 1) := by ring
    rw [e]
    nlinarith

theorem cornerTri_subset (hs : Setup θ ω) (hlt : ω < θ) : cornerTri θ ω ⊆ cornerT θ ω := by
  have hε0 : 0 < θ - ω := by linarith
  have hεπ : θ - ω < π := by linarith [hs.θ_le, hs.ω_pos, pi_gt_three]
  have hsε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi hε0 hεπ
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) hεπ
  have hτ0 : 0 < tan ((θ - ω) / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hsc := sin_sq_add_cos_sq (θ - ω)
  have hc1 := cos_le_one (θ - ω)
  refine convexHull_min ?_ (convex_cornerT θ ω)
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · simp [cornerT]; linarith
  · simp only [cornerT, cornerA1, mem_ofPred_eq, pt_zero, pt_one]
    refine ⟨le_rfl, by simp only [zero_mul, add_zero]; positivity, by linarith⟩
  · simp only [cornerT, cornerA2, mem_ofPred_eq, pt_zero, pt_one]
    have e : (tan ((θ - ω) / 2) - sin (θ - ω)) * sin (θ - ω) +
        (1 - cos (θ - ω)) * cos (θ - ω) = 0 := by linear_combination hτs - hsc
    refine ⟨by linarith, by linarith, by linarith⟩

/-- `R` maps the region `cornerT` to itself (it exchanges `y` and `p · n_ε`). -/
theorem mirrorθ_mem_cornerT {p : ℝ²} (hp : p ∈ cornerT θ ω) : mirrorθ θ ω p ∈ cornerT θ ω := by
  have e1 : (mirrorθ θ ω p) 1 = p 0 * sin (θ - ω) + p 1 * cos (θ - ω) := by
    rw [← inner_u_pi_div_two, inner_mirrorθ_u, inner_u_decomp,
      show π - (θ - ω) - π / 2 = π / 2 - (θ - ω) by ring, cos_pi_div_two_sub,
      sin_pi_div_two_sub]
  have e2 : (mirrorθ θ ω p) 0 * sin (θ - ω) + (mirrorθ θ ω p) 1 * cos (θ - ω) = p 1 := by
    have h := inner_mirrorθ_u θ ω (al θ ω) p
    rw [inner_u_al, show π - (θ - ω) - al θ ω = π / 2 by simp only [al]; ring,
      inner_u_pi_div_two] at h
    exact h
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by rw [e1]; exact h2, by rw [e2]; exact h1, by rw [e2, e1]; linarith⟩

/-- A linear function strictly below `c > 0` at `A₁` and `A₂` is strictly below `c` on the
closed region `cornerT` (in particular on `Δ_ε`). -/
lemma inner_lt_of_cornerT {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π) {p w : ℝ²} {c : ℝ}
    (hy : 0 ≤ p 1) (hn : 0 ≤ p 0 * sin ε + p 1 * cos ε)
    (hL : p 0 * sin ε + p 1 * cos ε + p 1 ≤ 1 - cos ε)
    (hc : 0 < c) (h1 : tan (ε / 2) * w 0 < c)
    (h2 : (tan (ε / 2) - sin ε) * w 0 + (1 - cos ε) * w 1 < c) : ⟪p, w⟫ < c := by
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 hε1
  have hτs := tan_half_mul_sin (φ := ε) (by linarith) hε1
  have hτc := tan_half_mul_one_add_cos hs.ne'
  have hκ : 0 < 1 - cos ε := by nlinarith [sin_sq_add_cos_sq ε]
  set N := p 0 * sin ε + p 1 * cos ε
  have e : (1 - cos ε) * ⟪p, w⟫ =
      N * (tan (ε / 2) * w 0) + p 1 * ((tan (ε / 2) - sin ε) * w 0 + (1 - cos ε) * w 1) := by
    rw [inner_eq]
    simp only [N]
    linear_combination (-(p 0 * w 0)) * hτs + (-(p 1 * w 0)) * hτc
  have h6 : (1 - cos ε) * ⟪p, w⟫ < (1 - cos ε) * c := by
    rw [e]
    rcases eq_or_lt_of_le hn with hN | hN
    · rw [← hN, zero_mul, zero_add]
      rcases eq_or_lt_of_le hy with hy0 | hy0
      · rw [← hy0, zero_mul]; positivity
      · have := mul_lt_mul_of_pos_left h2 hy0
        nlinarith
    · have h3 := mul_lt_mul_of_pos_left h1 hN
      have h4 := mul_le_mul_of_nonneg_left h2.le hy
      nlinarith
  exact lt_of_mul_lt_mul_left h6 hκ.le

/-- **Theorem 11.2.3, Steps 3–4**, closed form: under the two clearances at the time `t`, the
whole closed region `cornerT` (hence `Δ_ε`) lies in the open wedge `W_K(t)`. -/
theorem cornerT_subset_wedgeS (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t g : ℝ}
    (ht0 : 0 < t) (htε : t ≤ θ - ω) (htω : t < ω)
    (hP1 : pt (tan ((θ - ω) / 2) - g) 1 ∈ K)
    (hα : 1 < (cornerR θ K 0 - tan ((θ - ω) / 2)) * sin (θ - t))
    (hβ : 1 - cos ((θ - ω) + t) < g * sin t) : cornerT θ ω ⊆ wedgeS θ K t := by
  have hpi := pi_gt_three
  have hω := hs.ω_pos
  have hε0 : 0 < θ - ω := by linarith
  have hεπ : θ - ω < π := by linarith [hs.θ_lt_pi, hs.ω_pos]
  have hsε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi hε0 hεπ
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) hεπ
  have hτc := tan_half_mul_one_add_cos hsε.ne'
  have hτ0 : 0 < tan ((θ - ω) / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [hs.θ_le, hs.ω_pos])
  intro p hp
  obtain ⟨hy, hn, hL⟩ := hp
  set ε := θ - ω with hε
  set τ := tan (ε / 2)
  set X := cornerR θ K 0
  refine ⟨?_, ?_⟩
  · -- the `α`-wall
    have ha : X * sin (θ - t) ≤ supportFn K (al θ t) := by
      have := le_supportFn hK.isCompact (hK.cornerR_mem hs) (al θ t)
      rwa [inner_cornerR_u_al] at this
    have hS : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le])
    have hC : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hs.θ_le]⟩
    have hτC : τ * cos (θ - t) ≤ sin (θ - t) := by
      have hc2 : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have h3 : 0 ≤ sin (θ - t - ε / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.θ_le])
      rw [sin_sub] at h3
      simp only [τ]
      rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ hc2]
      linarith
    show ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1
    refine lt_of_lt_of_le (inner_lt_of_cornerT (c := X * sin (θ - t) - 1) hε0 hεπ hy hn hL ?_ ?_
      ?_) (by linarith)
    · nlinarith
    · rw [u_al_zero]; nlinarith
    · rw [u_al_zero, u_al_one]
      have : (1 - cos ε) * cos (θ - t) ≤ sin ε * sin (θ - t) := by
        rw [← hτs]; nlinarith
      nlinarith
  · -- the `β`-wall
    have hb : -((τ - g) * sin t) + cos t ≤ supportFn K (be t) := by
      have := le_supportFn hK.isCompact hP1 (be t)
      rwa [inner_u_be, pt_zero, pt_one, one_mul] at this
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith)
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hs.θ_le]⟩
    have hκ : 0 ≤ 1 - cos ε := by linarith [cos_le_one ε]
    have hA2 : (τ - sin ε) * -sin t + (1 - cos ε) * cos t <
        -((τ - g) * sin t) + cos t - 1 := by
      rw [cos_add] at hβ
      linarith
    have hA20 : 0 ≤ (τ - sin ε) * -sin t + (1 - cos ε) * cos t := by
      have : sin ε - τ = τ * cos ε := by linarith
      have : 0 ≤ τ * cos ε * sin t := by
        have := hs.cos_ε_pos
        positivity
      nlinarith
    show ⟪p, u (be t)⟫ < supportFn K (be t) - 1
    refine lt_of_lt_of_le (inner_lt_of_cornerT (c := -((τ - g) * sin t) + cos t - 1) hε0 hεπ hy
      hn hL (by linarith) ?_ ?_) (by linarith)
    · rw [u_be_zero]
      have : 0 ≤ sin ε * sin t + (1 - cos ε) * cos t := by positivity
      nlinarith
    · rw [u_be_zero, u_be_one]; exact hA2

/-! ### The corner lemma -/

/-- **Theorem 11.2.3, Steps 1–4**, for a cap normalized by `(V_R(RK))₁ ≤ (V_R(K))₁`: if the top
edge contains the segment `[C − (w°_K, 0), C]`, then some open wedge `W_K(t)`, `0 < t < ω`,
contains the closed region `cornerT ⊇ Δ_ε`. -/
theorem t1123_core (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hP : ∀ g, 0 ≤ g → g ≤ gapWInfθ θ ω K → pt (tan ((θ - ω) / 2) - g) 1 ∈ K)
    {m : ℝ} (hA : m ≤ areaθ θ ω K) (hm2 : 2 / sin θ ≤ m) (hm : 2 < m)
    (hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0) :
    ∃ t, 0 < t ∧ t < ω ∧ cornerT θ ω ⊆ wedgeS θ K t := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hc : 0 < cos (θ - ω) := hs.cos_ε_pos
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hX1 := hK.cornerR_mul_sin_le hs
  have hAK : areaθ θ ω K ≤ (volume K).toReal := by
    rw [areaθ]; linarith [ENNReal.toReal_nonneg (a := volume (nicheθ θ ω K))]
  have hA' := hK.toReal_volume_le_areaA hs hlt hX
  have hd1 : (cornerR θ K 0 - tan ((θ - ω) / 2)) * tan (θ - ω) ≤ 1 := by
    rw [tan_eq_sin_div_cos (θ - ω), ← mul_div_assoc, div_le_one hc]; nlinarith
  obtain ⟨h2ε, t, ht0, htε, hα, hβ⟩ := corner_time hε0 (by linarith [hs.ω_pos]) hs.θ_le
    hm2 hm hd1 (by linarith)
  have htω : t < ω := by linarith
  have hgW := le_gapWInfθ hs (fun t' ht' => hK.chord_le_gapWθ hs hlt ht')
  have hP1 := hP _ (Real.sqrt_nonneg _) hgW
  exact ⟨t, ht0, htω, cornerT_subset_wedgeS hs hlt hK ht0 htε htω hP1 hα hβ⟩

/-- **Theorem 11.2.3** (Corner lemma), for every `ω`-cap with the two side-length bounds of
Theorem 11.2.2. Let `0 < ε = θ − ω < θ ≤ π/2` and let `K` be an `ω`-cap with
`σ_K({π/2}) ≥ w°_K` and `σ_K({π/2 − ε}) ≥ z°_K`. If `A_ω(K) ≥ m`, `m ≥ 2 csc θ` and `m > 2`,
then

1. `Δ_ε ⊂ W_K(t)` for some `0 < t < ω`;
2. `K ∖ N_ω(K)` has width at most one along every `n_{ε'} = u(π/2 − ε')`, `0 ≤ ε' ≤ ε`: any two
   of its points have projections onto `n_{ε'}` differing by at most one;
3. if also `N_ω(K) ⊆ K`, the rotation of `K ∖ N_ω(K)` by `+ε` is a sofa rotating by exactly `θ`
   in standard position (no translation is needed in the repository's normalization), and its
   area is `A_ω(K)`. -/
theorem theorem1123 (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hW : ENNReal.ofReal (gapWInfθ θ ω K) ≤ sigmaK K {π / 2})
    (hZ : ENNReal.ofReal (gapZInfθ θ ω K) ≤ sigmaK K {π / 2 - (θ - ω)})
    {m : ℝ} (hA : m ≤ areaθ θ ω K) (hm2 : 2 / sin θ ≤ m) (hm : 2 < m) :
    (∃ t ∈ Ioo 0 ω, cornerTri θ ω ⊆ wedgeS θ K t) ∧
    (∀ ε' ∈ Icc 0 (θ - ω), ∀ p ∈ K \ nicheθ θ ω K, ∀ q ∈ K \ nicheθ θ ω K,
      ⟪p, u (π / 2 - ε')⟫ - ⟪q, u (π / 2 - ε')⟫ ≤ 1) ∧
    (nicheθ θ ω K ⊆ K → IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) ∧
      (volume (rot (θ - ω) '' (K \ nicheθ θ ω K))).toReal = areaθ θ ω K) := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hε1 : θ - ω < π / 2 := by linarith [hs.θ_le, hs.ω_pos]
  -- Steps 1–4: one wedge contains `cornerT`
  have hT : ∃ t, 0 < t ∧ t < ω ∧ cornerT θ ω ⊆ wedgeS θ K t := by
    by_cases hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0
    · exact t1123_core hs hlt hK (fun g hg0 hg => t1123_top_mem hs hlt hK hW hg0 hg) hA hm2 hm hX
    · push Not at hX
      have hK' := hK.image_mirrorθ
      have hX' : cornerR θ (mirrorθ θ ω '' (mirrorθ θ ω '' K)) 0 ≤
          cornerR θ (mirrorθ θ ω '' K) 0 := by
        rw [mirrorθ_image_image]; exact hX.le
      have hP' : ∀ g, 0 ≤ g → g ≤ gapWInfθ θ ω (mirrorθ θ ω '' K) →
          pt (tan ((θ - ω) / 2) - g) 1 ∈ mirrorθ θ ω '' K := by
        intro g hg0 hg
        rw [← gapZInfθ_eq_gapWInfθ_mirror] at hg
        exact t1123_mirror_top_mem hs hlt hK hZ hg0 hg
      obtain ⟨t, ht0, htω, hsub⟩ := t1123_core hs hlt hK' hP' (by rwa [areaθ_mirrorθ]) hm2 hm hX'
      refine ⟨ω - t, by linarith, by linarith, fun p hp => ?_⟩
      have h1 : mirrorθ θ ω p ∈ wedgeS θ (mirrorθ θ ω '' K) t := hsub (mirrorθ_mem_cornerT hp)
      rw [← mirrorθ_mem_wedgeS_iff, mirrorθ_mirrorθ] at h1
      exact h1
  obtain ⟨t, ht0, htω, hsub⟩ := hT
  -- the triangle avoids `K ∖ N(K)`
  have hcut : ∀ p ∈ K \ nicheθ θ ω K,
      1 - cos (θ - ω) ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1 := by
    intro p ⟨hpK, hpN⟩
    by_contra hlt'
    push Not at hlt'
    obtain ⟨⟨h1, -⟩, h3, -⟩ := hK.subset_Pθ hpK
    rw [inner_u_al] at h3
    exact hpN ⟨⟨h1, by rw [inner_u_al]; exact h3⟩,
      mem_iUnion₂.2 ⟨t, ⟨ht0, htω⟩, hsub ⟨h1, h3, hlt'.le⟩⟩⟩
  refine ⟨⟨t, ⟨ht0, htω⟩, (cornerTri_subset hs hlt).trans hsub⟩, ?_, ?_⟩
  · intro ε' hε' p hp q hq
    have hproj : ∀ r : ℝ², ⟪r, u (π / 2 - ε')⟫ = r 0 * sin ε' + r 1 * cos ε' := by
      intro r
      rw [inner_u_decomp, cos_pi_div_two_sub, sin_pi_div_two_sub]
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hK.subset_Pθ hp.1
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hK.subset_Pθ hq.1
    rw [inner_u_al] at hp3 hp4 hq3 hq4
    obtain ⟨-, hwp⟩ := width_bound hε0 hε1 hε'.1 hε'.2 hp1 hp2 hp3 hp4 (hcut p hp)
    obtain ⟨hwq, -⟩ := width_bound hε0 hε1 hε'.1 hε'.2 hq1 hq2 hq3 hq4 (hcut q hq)
    rw [hproj, hproj]
    linarith
  · intro hN
    obtain ⟨hstd, -, -, hvol⟩ := thm555a θ ω K hs hK hN
    exact ⟨isStdSofa_rot_image hs hlt hstd hcut, by rw [volume_rot_image, hvol]⟩

end AngledSofa.Paper
