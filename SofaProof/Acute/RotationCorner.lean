import SofaProof.Acute.RotationSideLength
import SofaProof.Acute.RotationCornerArea
import Sofa.Thm152

/-!
# The corner lemma (Theorem 11.2.3) and `CornerStep`

Let `0 < ω < θ ≤ π/2`, `ε = θ − ω`, and let `K` be a balanced maximum ω-cap with
`A_ω(K) ≥ H(θ)`. Following the proof of **Theorem 11.2.3** (with `m = H(θ)`):

* Step 1 (`IsCapθ.toReal_volume_le_areaA`): with `X = (V_R)_1` and `d = X − tan(ε/2)`, after
  reflecting `K` if necessary, `|K| ≤ A_ε(d)`.
* Step 2 (`IsCapθ.chord_le_gapWθ`): the chord `g = √(1 − (1 − d tan ε)²)` satisfies `g ≤ w_K(t)`
  on `(0, ω)`, so by Theorem 11.2.2 the top edge contains `P₁ = C − (g, 0)`.
* Steps 3 and 4 (`corner_time`, `IsCapθ.mem_nicheθ_of_tri`): at a suitable time `t` the wedge
  `W_K(t)` contains the triangle `Δ_ε = conv{O, A₁, A₂}`, so `Δ_ε` minus its far edge lies in
  the niche.
* Step 5 (`isStdSofa_rot_image`): the rotation of `K ∖ N(K)` by `ε` is a sofa rotating by `θ` in
  standard position.

## Main statements

* `cornerStep : CornerStep`: Theorems 11.2.2 and 11.2.3 in the form used by Theorem 11.3.1.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Acute

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## Step 1: the area bound -/

/-- A cap with `(V_R(RK))_1 ≤ (V_R(K))_1` lies in the hexagon `R_{ε,d}`. -/
theorem IsCapθ.mem_hexagon (hs : Setup θ ω) (hK : IsCapθ θ ω K)
    (hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0) {p : ℝ²} (hp : p ∈ K) :
    0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) ∧
      p 0 * sin (θ - ω) + p 1 * cos (θ - ω) ≤ 1 ∧ p 0 ≤ cornerR θ K 0 ∧
      -(p 0 * cos (θ - ω)) + p 1 * sin (θ - ω) ≤ cornerR θ K 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hK.subset_Pθ hp
  rw [inner_u_al] at h3 h4
  refine ⟨h1, h2, h3, h4, hK.coord_le_cornerR hs hp, ?_⟩
  have hRp : mirrorθ θ ω p ∈ mirrorθ θ ω '' K := mem_image_of_mem _ hp
  have h5 := (hK.image_mirrorθ).coord_le_cornerR hs hRp
  rw [← inner_u_zero, inner_mirrorθ_u', mirror_const, sub_zero, inner_u_decomp, cos_pi_sub,
    sin_pi_sub] at h5
  linarith

theorem IsCapθ.tan_half_le_cornerR (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) :
    tan ((θ - ω) / 2) ≤ cornerR θ K 0 := by
  have := hK.coord_le_cornerR hs (topC_mem hs hK hlt)
  rwa [topC_zero] at this

theorem IsCapθ.cornerR_mul_sin_le (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    cornerR θ K 0 * sin (θ - ω) ≤ 1 := by
  have := (hK.subset_Pθ (hK.cornerR_mem hs)).2.2
  rwa [inner_cornerR_u_al] at this

/-- **Theorem 11.2.3, Step 1.** `|K| ≤ A_ε(d)` with `d = (V_R)_1 − tan(ε/2)`. -/
theorem IsCapθ.toReal_volume_le_areaA (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0) :
    (volume K).toReal ≤ 2 * (cornerR θ K 0 - tan ((θ - ω) / 2)) + tan ((θ - ω) / 2) -
      (cornerR θ K 0 - tan ((θ - ω) / 2)) ^ 2 * tan (θ - ω) := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hε1 : θ - ω < π / 2 := by linarith [hs.θ_le, hs.ω_pos]
  have hX0 := hK.tan_half_le_cornerR hs hlt
  have hX1 := hK.cornerR_mul_sin_le hs
  have hvol := volume_le_areaA hε0 hε1 hX0 hX1 hK.isCompact.measurableSet
    (fun p hp => hK.mem_hexagon hs hX hp)
  refine ENNReal.toReal_le_of_le_ofReal ?_ hvol
  -- `A_ε(d) ≥ d + τ ≥ 0` since `d tan ε ≤ 1`
  have hc : 0 < cos (θ - ω) := hs.cos_ε_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  set d := cornerR θ K 0 - tan ((θ - ω) / 2)
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hdt : d * tan (θ - ω) ≤ 1 := by
    rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_le_one hc]
    simp only [d]; nlinarith
  have hτ0 : 0 < tan ((θ - ω) / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  nlinarith

/-! ## Step 2: the floor clearance -/

/-- **Theorem 11.2.3, Step 2.** `g ≤ w_K(t)` for `t ∈ (0, ω)`, with
`g = √(1 − (1 − d tan ε)²)`. -/
theorem IsCapθ.chord_le_gapWθ (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t : ℝ}
    (ht : t ∈ Ioo 0 ω) :
    √(1 - (1 - (cornerR θ K 0 - tan ((θ - ω) / 2)) * tan (θ - ω)) ^ 2) ≤ gapWθ θ K t := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hc : 0 < cos (θ - ω) := hs.cos_ε_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hX0 := hK.tan_half_le_cornerR hs hlt
  have hX1 := hK.cornerR_mul_sin_le hs
  set ε := θ - ω with hε
  set X := cornerR θ K 0
  set τ := tan (ε / 2)
  set d := X - τ
  set U := 1 - d * tan ε with hU
  have hUn : X * sin ε + U * cos ε = 1 := by
    simp only [hU, d, tan_eq_sin_div_cos]
    field_simp
    linarith
  have hdt : d * tan ε ≤ 1 := by
    rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_le_one hc]
    simp only [d]; nlinarith
  have hU0 : 0 ≤ U := by linarith
  have hU1 : U ≤ 1 := by
    have : 0 ≤ d * tan ε := by
      have : 0 ≤ tan ε := by rw [tan_eq_sin_div_cos]; positivity
      have : 0 ≤ d := by simp only [d]; linarith
      positivity
    linarith
  set g := √(1 - U ^ 2) with hg
  have hg2 : g ^ 2 = 1 - U ^ 2 := Real.sq_sqrt (by nlinarith)
  set σ := θ - t with hσ
  have hσ1 : ε < σ := by simp only [hε, hσ]; linarith [ht.2]
  have hσ2 : σ < π / 2 := by simp only [hσ]; linarith [ht.1, hs.θ_le]
  have hsσ : 0 < sin σ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcσ : 0 < cos σ := cos_pos_of_mem_Ioo ⟨by linarith, hσ2⟩
  have hsσε : 0 ≤ sin (σ - ε) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- `a(t) ≤ ⟪U, u_α(t)⟫`
  have ha : supportFn K (al θ t) ≤ X * sin σ + U * cos σ := by
    rw [supportFn_le_iff hK.isCompact hK.nonempty]
    intro p hp
    have h5 := hK.coord_le_cornerR hs hp
    have h4 := (hK.subset_Pθ hp).2.2
    rw [inner_u_al, ← hε] at h4
    rw [inner_u_al, ← hσ]
    have key : cos ε * (X * sin σ + U * cos σ - (p 0 * sin σ + p 1 * cos σ)) =
        sin (σ - ε) * (X - p 0) + cos σ * (1 - (p 0 * sin ε + p 1 * cos ε)) := by
      rw [sin_sub σ ε]; linear_combination (cos σ) * hUn
    have : 0 ≤ sin (σ - ε) * (X - p 0) + cos σ * (1 - (p 0 * sin ε + p 1 * cos ε)) :=
      add_nonneg (mul_nonneg hsσε (by linarith)) (mul_nonneg hcσ.le (by linarith))
    rw [← key] at this
    have := (mul_nonneg_iff_of_pos_left hc).1 this
    linarith
  -- the unit segment from `p_* = (X − g, 0)` to `U`
  have hseg : g * sin σ + U * cos σ ≤ 1 := by
    have h1 : (g * sin σ + U * cos σ) ^ 2 + (g * cos σ - U * sin σ) ^ 2 = 1 := by
      have := sin_sq_add_cos_sq σ
      linear_combination (g ^ 2 + U ^ 2) * this + hg2
    nlinarith [sq_nonneg (g * cos σ - U * sin σ)]
  have hb : (supportFn K (al θ t) - 1) / sin σ ≤ X - g := by
    rw [div_le_iff₀ hsσ]; nlinarith
  simp only [gapWθ]
  rw [← hσ]
  linarith

/-! ## Steps 3 and 4: the triangle lies in the niche -/

/-- A point of the triangle `conv{O, A₁, A₂}` with its far edge `A₁A₂` removed, where
`A₁ = (τ, 0)` and `A₂ = C − n_ε = (τ − sin ε, 1 − cos ε)`, lies below every line that leaves
`A₁` and `A₂` strictly on its lower side and `O` strictly too. Points of `Υ` are described by
`y ≥ 0`, `p · n_ε ≥ 0`, and the cut by `p · n_ε + y < 1 − cos ε`. -/
lemma inner_lt_of_tri {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π) {p w : ℝ²} {c : ℝ} (hy : 0 ≤ p 1)
    (hn : 0 ≤ p 0 * sin ε + p 1 * cos ε) (hL : p 0 * sin ε + p 1 * cos ε + p 1 < 1 - cos ε)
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
  have h3 : N * (tan (ε / 2) * w 0) ≤ N * c := mul_le_mul_of_nonneg_left h1.le hn
  have h4 : p 1 * ((tan (ε / 2) - sin ε) * w 0 + (1 - cos ε) * w 1) ≤ p 1 * c :=
    mul_le_mul_of_nonneg_left h2.le hy
  have h5 : (N + p 1) * c < (1 - cos ε) * c := mul_lt_mul_of_pos_right hL hc
  have h6 : (1 - cos ε) * ⟪p, w⟫ < (1 - cos ε) * c := by nlinarith
  exact lt_of_mul_lt_mul_left h6 hκ.le

/-- **Theorem 11.2.3, Steps 3–4.** If at the time `t ∈ (0, ω)`, `t ≤ ε`, the two clearances
`d sin(θ − t) > 1` and `g sin t > 1 − cos(ε + t)` hold, and `P₁ = C − (g, 0) ∈ K`, then the
triangle `Δ_ε` (minus its far edge) lies in `W_K(t)`, hence in the niche. -/
theorem IsCapθ.mem_nicheθ_of_tri (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K) {t g : ℝ}
    (ht0 : 0 < t) (htε : t ≤ θ - ω) (htω : t < ω)
    (hP1 : pt (tan ((θ - ω) / 2) - g) 1 ∈ K)
    (hα : 1 < (cornerR θ K 0 - tan ((θ - ω) / 2)) * sin (θ - t))
    (hβ : 1 - cos ((θ - ω) + t) < g * sin t) {p : ℝ²} (hy : 0 ≤ p 1)
    (hn : 0 ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω))
    (hL : p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1 < 1 - cos (θ - ω)) :
    p ∈ nicheθ θ ω K := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hεπ : θ - ω < π := by linarith [hs.θ_lt_pi, hs.ω_pos]
  have hsε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi hε0 hεπ
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) hεπ
  have hτc := tan_half_mul_one_add_cos hsε.ne'
  have hτ0 : 0 < tan ((θ - ω) / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [hs.θ_le, hs.ω_pos])
  set ε := θ - ω with hε
  set τ := tan (ε / 2)
  set X := cornerR θ K 0
  refine ⟨⟨hy, by rw [inner_u_al]; exact hn⟩, mem_iUnion₂.2 ⟨t, ⟨ht0, htω⟩, ?_, ?_⟩⟩
  · -- the `α`-wall
    have ha : X * sin (θ - t) ≤ supportFn K (al θ t) := by
      have := le_supportFn hK.isCompact (hK.cornerR_mem hs) (al θ t)
      rwa [inner_cornerR_u_al] at this
    have hS : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_le])
    have hC : 0 ≤ cos (θ - t) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hs.θ_le]⟩
    -- `τ cos(θ − t) ≤ sin(θ − t)`
    have hτC : τ * cos (θ - t) ≤ sin (θ - t) := by
      have hc2 : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have h3 : 0 ≤ sin (θ - t - ε / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.θ_le])
      rw [sin_sub] at h3
      simp only [τ]
      rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ hc2]
      linarith
    show ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1
    refine lt_of_lt_of_le (inner_lt_of_tri (c := X * sin (θ - t) - 1) hε0 hεπ hy hn hL ?_ ?_ ?_)
      (by linarith)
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
    refine lt_of_lt_of_le (inner_lt_of_tri (c := -((τ - g) * sin t) + cos t - 1) hε0 hεπ hy hn hL
      (by linarith) ?_ ?_) (by linarith)
    · rw [u_be_zero]
      have : 0 ≤ sin ε * sin t + (1 - cos ε) * cos t := by positivity
      nlinarith
    · rw [u_be_zero, u_be_one]; exact hA2

/-! ## Step 5: the pre-rotation -/

/-- The width of the pentagon along `n_{ε'}`, `0 ≤ ε' ≤ ε`, is at most one: its projection lies
in `[M − 1, M]` with `M = ⟪C, n_{ε'}⟫`. -/
lemma width_bound {ε ε' x y : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) (h0 : 0 ≤ ε') (h1 : ε' ≤ ε)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hN0 : 0 ≤ x * sin ε + y * cos ε)
    (hN1 : x * sin ε + y * cos ε ≤ 1) (hcut : 1 - cos ε ≤ x * sin ε + y * cos ε + y) :
    cos ε' - sin ε' * cos ε / sin ε + sin ε' / sin ε - 1 ≤ x * sin ε' + y * cos ε' ∧
      x * sin ε' + y * cos ε' ≤ cos ε' - sin ε' * cos ε / sin ε + sin ε' / sin ε := by
  have hpi := pi_gt_three
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hsc := sin_sq_add_cos_sq ε
  set N := x * sin ε + y * cos ε
  set μ2 := sin ε' / sin ε
  set μ1 := cos ε' - μ2 * cos ε
  have hμ2 : 0 ≤ μ2 := div_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) hs.le
  have hμ1 : 0 ≤ μ1 := by
    have e : μ1 * sin ε = sin (ε - ε') := by
      simp only [μ1, μ2]; rw [sin_sub]; field_simp
    have : 0 ≤ sin (ε - ε') := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← e] at this
    exact (mul_nonneg_iff_of_pos_right hs).1 this
  have hf : x * sin ε' + y * cos ε' = μ1 * y + μ2 * N := by
    simp only [μ1, μ2, N]; field_simp; ring
  have hM : cos ε' - sin ε' * cos ε / sin ε + sin ε' / sin ε = μ1 + μ2 := by
    simp only [μ1, μ2]; ring
  have hi1 : μ1 + μ2 - (1 - cos ε) * μ2 = cos ε' := by simp only [μ1]; ring
  have hi2 : μ1 + μ2 - (1 - cos ε) * μ1 = cos (ε - ε') := by
    simp only [μ1, μ2]; rw [cos_sub]; field_simp; linear_combination (-(sin ε')) * hsc
  have hc1 := cos_le_one ε'
  have hc2 := cos_le_one (ε - ε')
  rw [hf, hM]
  constructor
  · rcases le_total μ1 μ2 with h | h
    · have : μ1 * (1 - cos ε) ≤ μ1 * y + μ2 * N := by nlinarith
      nlinarith
    · have : μ2 * (1 - cos ε) ≤ μ1 * y + μ2 * N := by nlinarith
      nlinarith
  · nlinarith

/-- Rotation commutes with hallways: `R_ε L(t − ε, y) = L(t, R_ε y)`. -/
theorem rot_mem_hallAt {ε t : ℝ} {y p : ℝ²} (hp : p ∈ hallAt θ (t - ε) y) :
    rot ε p ∈ hallAt θ t (rot ε y) := by
  rw [mem_hallAt_iff_sub] at hp ⊢
  rw [← rot_sub, inner_rot_u, inner_rot_u,
    show al θ t - ε = al θ (t - ε) by simp only [al]; ring,
    show be t - ε = be (t - ε) by simp only [be]; ring]
  exact hp

/-- **Theorem 11.2.3, Step 5.** If a sofa `S` rotating by `ω < θ` in standard position avoids
the triangle `Δ_ε` (i.e. lies in the closed pentagon `P_ε ∩ {p · n_ε + y ≥ 1 − cos ε}`), then
its rotation by `ε` is a sofa rotating by `θ` in standard position. -/
theorem isStdSofa_rot_image (hs : Setup θ ω) (hlt : ω < θ) {S : Set ℝ²}
    (hS : IsStdSofa θ ω S)
    (hcut : ∀ p ∈ S, 1 - cos (θ - ω) ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1) :
    IsStdSofa θ θ (rot (θ - ω) '' S) := by
  have hpi := pi_gt_three
  have hε0 : 0 < θ - ω := by linarith
  have hε1 : θ - ω < π / 2 := by linarith [hs.θ_le, hs.ω_pos]
  have hsθ := hs.sin_pos
  have hne : S.Nonempty := hS.isConnected.nonempty
  have hc' : IsCompact (rot (θ - ω) '' S) := hS.isCompact.image (continuous_rot _)
  have hsupp : ∀ φ, supportFn (rot (θ - ω) '' S) φ = supportFn S (φ - (θ - ω)) :=
    supportFn_rot_image hS.isCompact hne _
  have htop : supportFn (rot (θ - ω) '' S) (π / 2) = 1 := by
    rw [hsupp, show π / 2 - (θ - ω) = al θ ω by simp only [al]; ring, hS.supp_end]
  -- the coordinates of a point of `S`
  have hP : ∀ p ∈ S, (0 ≤ p 1 ∧ p 1 ≤ 1) ∧ 0 ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) ∧
      p 0 * sin (θ - ω) + p 1 * cos (θ - ω) ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hS.subset hp
    rw [inner_u_al] at h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨hc', hS.isConnected.image _ (continuous_rot _).continuousOn, ?_, htop, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, h2, h3⟩ := hP p hp
    have e : (rot (θ - ω) p) 1 = p 0 * sin (θ - ω) + p 1 * cos (θ - ω) := by
      rw [rot_coord_one]; ring
    refine ⟨⟨by rw [e]; exact h2, by rw [e]; exact h3⟩, ?_, ?_⟩ <;>
      rw [al_self, inner_u_pi_div_two, e]
    · exact h2
    · exact h3
  · rw [al_self]; exact htop
  · intro t ht
    rcases le_or_gt t (θ - ω) with hte | hte
    · -- `0 ≤ t ≤ ε`: the first arm
      set ε' := θ - ω - t with hε'
      set M := cos ε' - sin ε' * cos (θ - ω) / sin (θ - ω) + sin ε' / sin (θ - ω)
      refine ⟨cornerAt θ t (supportFn (rot (θ - ω) '' S) (al θ t)) M,
        fun q hq => firstArmAt_subset_hallAt θ t _ ?_⟩
      rw [mem_firstArmAt_iff_sub, inner_sub_left, inner_sub_left, inner_cornerAt_u_al hsθ.ne',
        inner_cornerAt_u_be hsθ.ne']
      have hα := le_supportFn hc' hq (al θ t)
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hP p hp
      have e : ⟪rot (θ - ω) p, u (be t)⟫ = p 0 * sin ε' + p 1 * cos ε' := by
        rw [inner_rot_u, inner_u_decomp, show be t - (θ - ω) = π / 2 - ε' by
          simp only [be, ε']; ring, cos_pi_div_two_sub, sin_pi_div_two_sub]
      obtain ⟨hw1, hw2⟩ := width_bound (ε' := ε') hε0 hε1 (by rw [hε']; linarith) (by
        rw [hε']; linarith [ht.1]) h1 h2 h3 h4 (hcut p hp)
      rw [e]
      exact ⟨by linarith, by linarith, by linarith⟩
    · -- `ε ≤ t ≤ θ`: the rotated supporting hallway at `t − ε`
      obtain ⟨y, hy⟩ := hS.fits (t - (θ - ω)) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨rot (θ - ω) y, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact rot_mem_hallAt (hy hp)

/-! ## Assembly -/

/-- The area functional is invariant under the reflection `R`. -/
theorem areaθ_mirrorθ (θ ω : ℝ) (K : Set ℝ²) :
    areaθ θ ω (mirrorθ θ ω '' K) = areaθ θ ω K := by
  rw [areaθ, areaθ, nicheθ_mirrorθ, mirrorθ, volume_mirror_image, volume_mirror_image]

/-- **Theorem 11.2.3** (with `m = H(θ)`), for a cap normalized by `(V_R(RK))_1 ≤ (V_R(K))_1`. -/
theorem corner_main (hs : Setup θ ω) (hlt : ω < θ) (hK : IsBalancedMaxCapθ θ ω K)
    (hm : hammersleyH θ ≤ areaθ θ ω K)
    (hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0) :
    ∃ S, IsStdSofa θ θ S ∧ areaθ θ ω K ≤ (volume S).toReal := by
  have hpi := pi_gt_three
  have hcap := hK.1
  have hN := thm663b θ ω K hs hK
  obtain ⟨hstd, -, -, hvol⟩ := thm555a θ ω K hs hcap hN
  have hε0 : 0 < θ - ω := by linarith
  have hc : 0 < cos (θ - ω) := hs.cos_ε_pos
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hX1 := hcap.cornerR_mul_sin_le hs
  -- Step 1
  have hAK : areaθ θ ω K ≤ (volume K).toReal := by
    rw [areaθ]; linarith [ENNReal.toReal_nonneg (a := volume (nicheθ θ ω K))]
  have hA := hcap.toReal_volume_le_areaA hs hlt hX
  have hd1 : (cornerR θ K 0 - tan ((θ - ω) / 2)) * tan (θ - ω) ≤ 1 := by
    rw [tan_eq_sin_div_cos (θ - ω), ← mul_div_assoc, div_le_one hc]; nlinarith
  -- Steps 3–4: the time `t`
  obtain ⟨h2ε, t, ht0, htε, hα, hβ⟩ := corner_time hε0 (by linarith [hs.ω_pos]) hs.θ_le
    (two_div_sin_le_hammersleyH hs.θ_pos hs.θ_le) (two_lt_hammersleyH hs.θ_pos hs.θ_le) hd1
    (by linarith)
  have htω : t < ω := by linarith
  -- Step 2: the top edge contains `P₁`
  have hP1 := hK.mem_top_segment hs hlt (Real.sqrt_nonneg _)
    (fun t' ht' => hcap.chord_le_gapWθ hs hlt ht')
  -- the triangle avoids `K ∖ N(K)`
  have hcut : ∀ p ∈ K \ nicheθ θ ω K,
      1 - cos (θ - ω) ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1 := by
    intro p ⟨hpK, hpN⟩
    by_contra hlt'
    push Not at hlt'
    obtain ⟨⟨h1, -⟩, h3, -⟩ := hcap.subset_Pθ hpK
    rw [inner_u_al] at h3
    exact hpN (hcap.mem_nicheθ_of_tri hs hlt ht0 htε htω hP1 hα hβ h1 h3 hlt')
  -- Step 5
  refine ⟨rot (θ - ω) '' (K \ nicheθ θ ω K), isStdSofa_rot_image hs hlt hstd hcut, ?_⟩
  rw [volume_rot_image, hvol]

/-- **Theorems 11.2.2 and 11.2.3** (with `m = H(θ)`), in the form used by Theorem 11.3.1. -/
theorem cornerStep : CornerStep := by
  intro θ ω B hω0 hωθ hθ1 hB hm
  have hs : Setup θ ω := ⟨by linarith, hθ1, hω0, hωθ.le⟩
  by_cases hX : cornerR θ (mirrorθ θ ω '' B) 0 ≤ cornerR θ B 0
  · exact corner_main hs hωθ hB hm hX
  · push Not at hX
    have hB' := hB.image_mirrorθ hs
    have hm' : hammersleyH θ ≤ areaθ θ ω (mirrorθ θ ω '' B) := by rwa [areaθ_mirrorθ]
    have hX' : cornerR θ (mirrorθ θ ω '' (mirrorθ θ ω '' B)) 0 ≤
        cornerR θ (mirrorθ θ ω '' B) 0 := by
      rw [mirrorθ_image_image]; exact hX.le
    obtain ⟨S, hS, hvS⟩ := corner_main hs hωθ hB' hm' hX'
    exact ⟨S, hS, by rwa [areaθ_mirrorθ] at hvS⟩

end AngledSofa.Acute
