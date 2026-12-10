import SofaProof.AcuteMono.Limits
import SofaProof.AcuteMono.Degenerate
import SofaProof.FiveSofa.PhiBound

/-!
# The cuts tend to the origin at `φ*` (Theorem 10.5.1, the limit at `φ*`)

We prove `AcuteMono.CutsTendToZero`: `(φ(θ), ψ(θ)) → (0, 0)` as `θ ↓ φ*`.  The paper uses the
implicit function theorem at the origin (Appendix A, Remark A.3.2).  We avoid it with an
estimate at `θ = φ*` near the origin and the skeleton of Section A.2.1 at `θ > φ*`.

* **At `θ = φ*`, near the origin** (`local_pos`): `N(0, 0) = 0` (Lemma 8.6.1, `ζ(φ*) = 0`),
  `N_ψ(0, 0) = 1 - c / s² > 0` and `T_φ(0, 0) = -b < 0`.  So for small `z > 0`:
  `N(0, z) ≥ κ z`, `T(0, z) ≤ z² / 4` (Step 4 of Section A.2.1), and on `[0, z]`, `T` falls
  at rate at least `δ` while `N` falls at rate at most `L`.  Every zero `φ' ∈ [0, z]` of
  `T(·, z)` therefore has `φ' ≤ z² / (4 δ)` and `N(φ', z) ≥ κ z - L z² / (4 δ) > 0`.
* **At `θ > φ*`** (`neg_below_root`): along the graph `T = 0` of Section A.2.1, `N < 0`
  strictly before the solution `ψ(θ)`, since `N < 0` near the origin and the solution is the
  only zero of `N` on the graph.
* If `ψ(θ) ≥ ε` for `θ` arbitrarily close to `φ*`, then at a fixed small `z < ε` these angles
  carry zeros of `T(·, z)` with `N < 0`; a limit point at `θ = φ*` is a zero of `T(·, z)` with
  `N ≤ 0`, which the first point excludes.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase

/-! ## Elementary facts at `φ*` -/

theorem sin_phiStar_pos : 0 < sin φStar :=
  sin_pos_of_pos_of_lt_pi φStar_pos' (by linarith [φStar_lt_pi_div_two', pi_pos])

theorem cos_phiStar_pos : 0 < cos φStar :=
  cos_pos_of_mem_Ioo ⟨by linarith [φStar_pos', pi_pos], φStar_lt_pi_div_two'⟩

theorem pi_div_three_lt_phiStar : π / 3 < φStar := by linarith [FiveSofa.lt_φStar']

theorem cos_phiStar_le_half : cos φStar ≤ 1 / 2 := by
  have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [φStar_lt_pi_div_two', pi_pos])
    pi_div_three_lt_phiStar.le
  rwa [cos_pi_div_three] at this

/-- `c < s²` at `φ*`, i.e. `F₁(0) = c / s² < 1`. -/
theorem cos_lt_sin_sq_phiStar : cos φStar < sin φStar ^ 2 := by
  have h := cos_phiStar_le_half
  have hc := cos_phiStar_pos
  nlinarith [sin_sq_add_cos_sq φStar]

/-- **Lemma 8.6.1 at `φ*`**: `N(0, 0) = N₁(φ*) = 0`, since `ζ(φ*) = 0`. -/
theorem Nres_origin_phiStar : Nres φStar 0 0 = 0 := by
  obtain ⟨h0, h1, hz⟩ := phiStarSpec_φStar_unconditional
  have hs := sin_phiStar_pos
  have hc := cos_phiStar_pos
  have hc1 : cos φStar < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
    simpa using this
  rw [Nres_origin hs.ne' h0.le]
  have hk := mul_F0 φStar 0 φStar
  rw [sub_zero] at hk
  have hpos : 0 < 1 + 2 * cos φStar - cos φStar ^ 2 := by nlinarith
  have hX : exp (cos φStar / sin φStar * φStar) = 1 + 2 * cos φStar - cos φStar ^ 2 := by
    rw [← exp_log hpos]
    congr 1
    linarith [mul_comm φStar (cos φStar / sin φStar)]
  have e : F0 φStar 0 φStar / sin φStar = (exp (cos φStar / sin φStar * φStar) - 1) / cos φStar := by
    rw [eq_div_iff hc.ne', ← hk]
    field_simp
  rw [e, hX]
  have : (1 + 2 * cos φStar - cos φStar ^ 2 - 1) / cos φStar = 2 - cos φStar := by
    field_simp; ring
  rw [this]
  simp

/-! ## Continuity at the fixed angle `φ*` -/

theorem mem_Dom_phiStar {p : ℝ × ℝ} (hp : p ∈ Skeleton.tri (φStar / 2)) :
    (φStar, p.1, p.2) ∈ Dom :=
  ⟨φStar_pos', by linarith [φStar_lt_pi_div_two', pi_pos], hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

theorem continuousOn_Nres_tri :
    ContinuousOn (fun p : ℝ × ℝ => Nres φStar p.1 p.2) (Skeleton.tri (φStar / 2)) :=
  continuousOn_Nres_Dom.comp (f := fun p : ℝ × ℝ => ((φStar, p.1, p.2) : ℝ × ℝ × ℝ))
    ((continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn)
    fun _ hp => mem_Dom_phiStar hp

theorem continuousOn_Tres_tri :
    ContinuousOn (fun p : ℝ × ℝ => Tres φStar p.1 p.2) (Skeleton.tri (φStar / 2)) :=
  continuousOn_Tres_Dom.comp (f := fun p : ℝ × ℝ => ((φStar, p.1, p.2) : ℝ × ℝ × ℝ))
    ((continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn)
    fun _ hp => mem_Dom_phiStar hp

theorem slopeP_pos_tri {p : ℝ × ℝ} (hp : p ∈ Skeleton.tri (φStar / 2)) :
    0 < slopeP φStar p.1 p.2 :=
  slope_pos_tri φStar_pos' (by linarith [φStar_lt_pi_div_two', pi_pos]) hp

/-! ## The edge `φ = 0` at `φ*` -/

/-- `∂_ψ N` on the edge `φ = 0`: `(1 - F₁(ψ)) B_N(0, ψ)`. -/
def edgeDer (ψ : ℝ) : ℝ :=
  (1 - midArm φStar 0 (cos φStar / sin φStar) ψ / sin φStar) * BNf φStar 0 ψ

theorem continuous_edgeDer : Continuous edgeDer := by
  have := continuous_F0 φStar 0
  unfold edgeDer midArm BNf
  fun_prop

theorem edgeDer_zero : edgeDer 0 = 1 - cos φStar / sin φStar ^ 2 := by
  simp [edgeDer, midArm, BNf, F0_self]
  field_simp

theorem edgeDer_zero_pos : 0 < edgeDer 0 := by
  rw [edgeDer_zero, sub_pos, div_lt_one (pow_pos sin_phiStar_pos 2)]
  exact cos_lt_sin_sq_phiStar

theorem hasDerivAt_Nres_edge {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < φStar - ψ) :
    HasDerivAt (fun ψ => Nres φStar 0 ψ) (edgeDer ψ) ψ := by
  have hm : slopeP φStar 0 ψ ≠ 0 := by
    simp only [slopeP, sin_zero, mul_zero, sub_zero, sub_zero]; exact sin_phiStar_pos.ne'
  refine (hasDerivAt_Nres_psi sin_phiStar_pos.ne' hm h0 h1).congr_deriv ?_
  simp [nf, hf, edgeDer, dOf_zero]

theorem continuousOn_Nres_edge {a : ℝ} (ha : a < φStar / 2) :
    ContinuousOn (fun ψ => Nres φStar 0 ψ) (Icc 0 a) :=
  continuousOn_Nres_tri.comp (f := fun ψ : ℝ => ((0 : ℝ), ψ))
    ((continuous_const.prodMk continuous_id).continuousOn)
    fun x hx => ⟨le_rfl, hx.1, by linarith [hx.2], by linarith [φStar_pos']⟩

/-- **The edge estimate for `N`**: `N(0, z) ≥ κ z` for small `z ≥ 0`. -/
theorem Nres_edge_lower : ∃ a > 0, a < φStar / 2 ∧ ∃ κ > 0,
    ∀ z ∈ Icc 0 a, κ * z ≤ Nres φStar 0 z := by
  have hpos := edgeDer_zero_pos
  have hev : ∀ᶠ ψ in 𝓝 (0 : ℝ), edgeDer 0 / 2 < edgeDer ψ :=
    continuous_edgeDer.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hθ := φStar_pos'
  obtain ⟨a, ha⟩ : ∃ a, a = min (ε / 2) (φStar / 4) := ⟨_, rfl⟩
  have ha1 : a ≤ ε / 2 := ha ▸ min_le_left _ _
  have ha2 : a ≤ φStar / 4 := ha ▸ min_le_right _ _
  have ha0 : 0 < a := ha ▸ lt_min (by linarith) (by linarith)
  refine ⟨a, ha0, by linarith, edgeDer 0 / 2, by linarith, ?_⟩
  intro z hz
  have hmono : MonotoneOn (fun ψ => Nres φStar 0 ψ - edgeDer 0 / 2 * ψ) (Icc 0 a) := by
    refine FiveSofa.monotoneOn_Icc_of_deriv (f' := fun ψ => edgeDer ψ - edgeDer 0 / 2)
      ((continuousOn_Nres_edge (by linarith)).sub (by fun_prop))
      (fun x hx => ((hasDerivAt_Nres_edge hx.1 (by linarith [hx.2])).sub
        ((hasDerivAt_id x).const_mul _)).congr_deriv (by simp)) fun x hx => ?_
    have := hball (show dist x 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])
    linarith
  have := hmono ⟨le_rfl, ha0.le⟩ hz hz.1
  simp only [mul_zero, sub_zero, Nres_origin_phiStar] at this
  linarith

/-- **The edge estimate for `T`** (Step 4 of Section A.2.1): `T(0, z) ≤ z² / 4`. -/
theorem Tres_edge_upper {z : ℝ} (hz : z ∈ Icc 0 (φStar / 2)) :
    Tres φStar 0 z ≤ z ^ 2 / 4 := by
  have hs := sin_phiStar_pos
  have hc := cos_phiStar_pos
  rw [Tres_zero_eq hs.ne' hz.1 (by linarith [hz.2])]
  have hF1 : ∀ y, 0 ≤ y → 0 ≤ F1 φStar y := fun y hy => by
    unfold F1 G1
    have := F0_nonneg (θ := φStar) (φ := 0) (t := y) hy
    have : 0 ≤ cos φStar / sin φStar := div_nonneg hc.le hs.le
    positivity
  have hle : ∫ y in (0 : ℝ)..z, (1 - F1 φStar y) * sin y ≤ ∫ y in (0 : ℝ)..z, y := by
    refine intervalIntegral.integral_mono_on hz.1 ?_ (continuous_id.intervalIntegrable _ _)
      fun y hy => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have := continuous_F0 φStar 0
      unfold F1 G1
      fun_prop
    · have h1 := hF1 y hy.1
      have h2 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1
        (by linarith [hy.2, hz.2, φStar_lt_pi_div_two', pi_pos])
      have h3 := sin_le hy.1
      nlinarith
  rw [integral_id] at hle
  linarith

/-! ## The rates of `T` and `N` in `φ` near the origin at `φ*` -/

/-- `∂_φ T` (`hasDerivAt_Tres_phi`). -/
def rateT (p : ℝ × ℝ) : ℝ :=
  Mf φStar p.1 p.2 / slopeP φStar p.1 p.2 * TdOf φStar p.1 p.2 +
    (NC φStar p.1 p.2 (dOf φStar p.1 p.2) - bOf φStar p.1 p.2)

/-- `∂_φ N` (`hasDerivAt_Nres_phi`). -/
def rateN (p : ℝ × ℝ) : ℝ :=
  Mf φStar p.1 p.2 / slopeP φStar p.1 p.2 * NdOf φStar p.1 p.2 -
    TC φStar p.1 p.2 (dOf φStar p.1 p.2) -
    (dOf φStar p.1 p.2 + bOf φStar p.1 p.2 * cos φStar) / sin φStar

theorem continuousOn_rates :
    ContinuousOn rateT (Skeleton.tri (φStar / 2)) ∧
      ContinuousOn rateN (Skeleton.tri (φStar / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun q : Skeleton.tri (φStar / 2) => (q : ℝ × ℝ).1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun q : Skeleton.tri (φStar / 2) => (q : ℝ × ℝ).2 :=
    continuous_snd.comp continuous_subtype_val
  have hθ : Continuous fun _ : Skeleton.tri (φStar / 2) => φStar := continuous_const
  have hs : ∀ _ : Skeleton.tri (φStar / 2), sin φStar ≠ 0 := fun _ => sin_phiStar_pos.ne'
  have hm : ∀ q : Skeleton.tri (φStar / 2), slopeOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 ≠ 0 :=
    fun q => (slopeP_pos_tri q.2).ne'
  have hd := continuous_dOf' hθ hs h1 h2 hm
  have hB := continuous_Bcoef' hθ hs h1 h2 (x := fun q => φStar - (q : ℝ × ℝ).1) (by fun_prop)
  have hC := continuous_Ccoef' hθ hs h1 h2 (x := fun q => φStar - (q : ℝ × ℝ).1) (by fun_prop)
  have hN := continuous_NC' hθ hs h1 h2 hd
  have hT := continuous_TC' hθ hs h1 h2 hd
  have hsl : Continuous fun q : Skeleton.tri (φStar / 2) =>
      slopeP φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 := by
    unfold slopeP; fun_prop
  have hMs : Continuous fun q : Skeleton.tri (φStar / 2) =>
      Mf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 / slopeP φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 := by
    refine Continuous.div ?_ hsl fun q => (slopeP_pos_tri q.2).ne'
    unfold Mf bOf
    exact Continuous.div (by fun_prop) continuous_const fun _ => sin_phiStar_pos.ne'
  have hb : Continuous fun q : Skeleton.tri (φStar / 2) =>
      bOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 := by
    unfold bOf; fun_prop
  constructor
  · change Continuous fun q : Skeleton.tri (φStar / 2) =>
      Mf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 / slopeP φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 *
        TdOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 +
      (NC φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 (dOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2) -
        bOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2)
    unfold TdOf
    fun_prop
  · change Continuous fun q : Skeleton.tri (φStar / 2) =>
      Mf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 / slopeP φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 *
        NdOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 -
      TC φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 (dOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2) -
      (dOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 + bOf φStar (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 *
        cos φStar) / sin φStar
    unfold NdOf
    refine Continuous.sub (by fun_prop) (Continuous.div (by fun_prop) continuous_const
      fun _ => sin_phiStar_pos.ne')

theorem origin_mem_tri : ((0 : ℝ), (0 : ℝ)) ∈ Skeleton.tri (φStar / 2) :=
  ⟨le_rfl, le_rfl, by linarith [φStar_pos'], by linarith [φStar_pos']⟩

/-- `T_φ(0, 0) = -b(0, 0) < 0` at `φ*`, since `𝒱_T(0, 0) = 0` and `N(0, 0) = 0`. -/
theorem rateT_origin_neg : rateT (0, 0) < 0 := by
  have hs := sin_phiStar_pos
  have hc := cos_phiStar_pos
  have hTd : TdOf φStar 0 0 = 0 := by simp [TdOf]; ring
  have hNC : NC φStar 0 0 (dOf φStar 0 0) = 0 := by
    rw [← Nres_eq_NC hs.ne' le_rfl (by linarith [φStar_pos']), Nres_origin_phiStar]
  have hb : 0 < bOf φStar 0 0 := by
    unfold bOf
    rw [dOf_zero]
    have := Bcoef_pos (θ := φStar) (φ := 0) (ψ := 0) hs le_rfl
    have := Ccoef_nonneg (θ := φStar) (φ := 0) (ψ := 0) hs le_rfl (by linarith [φStar_pos'])
    have : 0 < cos φStar / sin φStar := div_pos hc hs
    positivity
  simp only [rateT]
  rw [hTd, hNC]
  linarith

/-- Near the origin, `T` falls at rate at least `δ` and `N` falls at rate at most `L`. -/
theorem rates_near_origin : ∃ r > 0, ∃ δ > 0, ∃ L > 0, ∀ p ∈ Skeleton.tri (φStar / 2),
    p.1 < r → p.2 < r → rateT p ≤ -δ ∧ -L ≤ rateN p := by
  obtain ⟨hcT, hcN⟩ := continuousOn_rates
  have hneg := rateT_origin_neg
  obtain ⟨r₁, hr₁, h₁⟩ := Skeleton.eps_of_continuousOn hcT origin_mem_tri (ε := -rateT (0, 0) / 2)
    (by linarith)
  obtain ⟨r₂, hr₂, h₂⟩ := Skeleton.eps_of_continuousOn hcN origin_mem_tri (ε := 1) one_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, -rateT (0, 0) / 2, by linarith, |rateN (0, 0)| + 1,
    by positivity, fun p hp hp1 hp2 => ?_⟩
  have hm1 := min_le_left r₁ r₂
  have hm2 := min_le_right r₁ r₂
  have a1 : |p.1 - (0 : ℝ)| < r₁ := by rw [sub_zero, abs_of_nonneg hp.1]; linarith
  have a2 : |p.2 - (0 : ℝ)| < r₁ := by rw [sub_zero, abs_of_nonneg (hp.1.trans hp.2.1)]; linarith
  have b1 : |p.1 - (0 : ℝ)| < r₂ := by rw [sub_zero, abs_of_nonneg hp.1]; linarith
  have b2 : |p.2 - (0 : ℝ)| < r₂ := by rw [sub_zero, abs_of_nonneg (hp.1.trans hp.2.1)]; linarith
  have e1 := h₁ p hp a1 a2
  have e2 := h₂ p hp b1 b2
  rw [abs_lt] at e1 e2
  constructor
  · linarith [e1.2]
  · linarith [e2.1, neg_abs_le (rateN (0, 0))]

/-! ## No zero of `T` with `N ≤ 0` near the origin at `φ*` -/

/-- **The local estimate at `φ*`**: near the origin, `N > 0` at every zero of `T(·, z)` in
`[0, z]`. -/
theorem local_pos : ∃ a > 0, a < φStar / 2 ∧
    ∀ z ∈ Ioo 0 a, ∀ φ ∈ Icc 0 z, Tres φStar φ z = 0 → 0 < Nres φStar φ z := by
  obtain ⟨aN, haN, haN2, κ, hκ, hNe⟩ := Nres_edge_lower
  obtain ⟨r, hr, δ, hδ, L, hL, hrates⟩ := rates_near_origin
  have hs := sin_phiStar_pos
  obtain ⟨a, ha⟩ : ∃ a, a = min (min aN r) (4 * δ * κ / L) := ⟨_, rfl⟩
  have ha1 : a ≤ aN := ha ▸ (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a ≤ r := ha ▸ (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : a ≤ 4 * δ * κ / L := ha ▸ min_le_right _ _
  have ha0 : 0 < a := ha ▸ lt_min (lt_min haN hr) (by positivity)
  refine ⟨a, ha0, by linarith, fun z hz φ hφ hT => ?_⟩
  have hz2 : z < φStar / 2 := by linarith [hz.2]
  have htri : ∀ x ∈ Icc 0 z, ((x, z) : ℝ × ℝ) ∈ Skeleton.tri (φStar / 2) :=
    fun x hx => ⟨hx.1, hx.2, hz2.le, by linarith [hx.2]⟩
  have hcT : ContinuousOn (fun x => Tres φStar x z) (Icc 0 z) :=
    continuousOn_Tres_tri.comp (f := fun x : ℝ => (x, z))
      ((continuous_id.prodMk continuous_const).continuousOn) htri
  have hcN : ContinuousOn (fun x => Nres φStar x z) (Icc 0 z) :=
    continuousOn_Nres_tri.comp (f := fun x : ℝ => (x, z))
      ((continuous_id.prodMk continuous_const).continuousOn) htri
  have hm : ∀ x ∈ Ioo 0 z, slopeP φStar x z ≠ 0 := fun x hx =>
    (slopeP_pos_tri (htri x (Ioo_subset_Icc_self hx))).ne'
  have hzz : z ≤ φStar - z := by linarith
  have hrt : ∀ x ∈ Ioo 0 z, rateT (x, z) ≤ -δ ∧ -L ≤ rateN (x, z) := fun x hx =>
    hrates _ (htri x (Ioo_subset_Icc_self hx)) (by simp only; linarith [hx.2, hz.2])
      (by simp only; linarith [hz.2])
  -- `T(·, z) + δ x` decreases and `N(·, z) + L x` increases on `[0, z]`
  have hTa : AntitoneOn (fun x => Tres φStar x z + δ * x) (Icc 0 z) := by
    refine FiveSofa.antitoneOn_Icc_of_deriv (f' := fun x => rateT (x, z) + δ)
      (hcT.add (by fun_prop)) (fun x hx => ?_) fun x hx => by linarith [(hrt x hx).1]
    have := hasDerivAt_Tres_phi hs.ne' (hm x hx) hx.2 hzz
    exact this.add ((hasDerivAt_id x).const_mul δ |>.congr_deriv (by simp))
  have hNm : MonotoneOn (fun x => Nres φStar x z + L * x) (Icc 0 z) := by
    refine FiveSofa.monotoneOn_Icc_of_deriv (f' := fun x => rateN (x, z) + L)
      (hcN.add (by fun_prop)) (fun x hx => ?_) fun x hx => by linarith [(hrt x hx).2]
    have := hasDerivAt_Nres_phi hs.ne' (hm x hx) hx.2 hzz
    exact this.add ((hasDerivAt_id x).const_mul L |>.congr_deriv (by simp))
  have h0z : (0 : ℝ) ∈ Icc 0 z := ⟨le_rfl, hz.1.le⟩
  have e1 := hTa h0z hφ hφ.1
  have e2 := hNm h0z hφ hφ.1
  simp only [mul_zero, add_zero] at e1 e2
  rw [hT] at e1
  have hTe := Tres_edge_upper (z := z) ⟨hz.1.le, hz2.le⟩
  have hNz := hNe z ⟨hz.1.le, by linarith [hz.2]⟩
  -- `δ φ ≤ z² / 4` and `L z < 4 δ κ`
  have hφb : δ * φ ≤ z ^ 2 / 4 := by linarith
  have hLz : L * z < 4 * δ * κ := by
    have : z < 4 * δ * κ / L := by linarith [hz.2]
    rwa [lt_div_iff₀ hL, mul_comm] at this
  have h4 : 4 * δ * (L * φ) ≤ L * z ^ 2 := by nlinarith
  have h5 : L * z ^ 2 < 4 * δ * κ * z := by nlinarith [hz.1]
  have h6 : L * φ < κ * z := by
    by_contra hc
    push Not at hc
    nlinarith
  linarith

/-! ## Before the solution, `N < 0` on the graph `T = 0` (`θ > φ*`) -/

/-- For `φ* < θ ≤ π / 2` and `0 < z < ψ(θ)`, the zero of `T(·, z)` in `(0, z)` has `N < 0`
(Section A.2.1: `N < 0` on the graph near the origin, and the solution is the only zero of `N`
on the graph). -/
theorem neg_below_root {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) {z : ℝ} (hz0 : 0 < z)
    (hz : z < (cuts θ).2) :
    ∃ φ ∈ Ioo 0 z, Tres θ φ z = 0 ∧ Nres θ φ z < 0 := by
  have hyp := skeletonHyp_of_gt h₀ h₁
  obtain ⟨hc1, hc2, hc3, hcN, hcT⟩ := cutRoot_cuts h₀ h₁
  have hzH : z < θ / 2 := by linarith
  obtain ⟨hΦ, hTΦ⟩ := Skeleton.Φ_spec hyp hz0 hzH
  refine ⟨_, hΦ, hTΦ, ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨a, ha0, haH, hneg⟩ := Skeleton.exists_neg hyp
  rcases le_or_gt z a with hza | hza
  · linarith [hneg z hz0 hza]
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hza.le
    ((Skeleton.continuousOn_hN hyp).mono (Icc_subset_Ioo ha0 hzH))
    ⟨(hneg a ha0 le_rfl).le, hge⟩
  have hw0' : 0 < w := by linarith [hw.1]
  have hwH : w < θ / 2 := by linarith [hw.2]
  obtain ⟨⟨hΦw0, hΦw⟩, hTw⟩ := Skeleton.Φ_spec hyp hw0' hwH
  have huniq := (Skeleton.existsUnique hyp).unique
    (y₁ := (Skeleton.Φ (Tres θ) w, w)) ⟨hΦw0, hΦw, hwH, hw0, hTw⟩
    (y₂ := cuts θ) ⟨hc1, hc2, by linarith, hcN, hcT⟩
  have : w = (cuts θ).2 := congrArg Prod.snd huniq
  linarith [hw.2]

/-! ## The limit at `φ*` -/

/-- The second cut tends to `0` as `θ ↓ φ*`. -/
theorem tendsto_cuts_snd : Tendsto (fun θ => (cuts θ).2) (𝓝[>] φStar) (𝓝 0) := by
  have hbr := eventually_mem_branch
  have hpos : ∀ᶠ θ in 𝓝[>] φStar, 0 < (cuts θ).2 := hbr.mono fun θ hθ => by
    obtain ⟨h1, h2, -⟩ := cutRoot_cuts hθ.1 hθ.2.le
    linarith
  refine tendsto_order.2 ⟨fun b hb => hpos.mono fun θ hθ => hb.trans hθ, fun ε hε => ?_⟩
  by_contra hn
  rw [not_eventually] at hn
  have hfr : ∃ᶠ θ in 𝓝[>] φStar, θ ∈ Ioo φStar (π / 2) ∧ ε ≤ (cuts θ).2 :=
    (hn.and_eventually hbr).mono fun θ h => ⟨h.2, not_lt.mp h.1⟩
  obtain ⟨u, hu, hpu⟩ := exists_seq_forall_of_frequently hfr
  obtain ⟨a, ha0, ha2, hloc⟩ := local_pos
  obtain ⟨z, hz⟩ : ∃ z, z = min ε a / 2 := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ by have := lt_min hε ha0; linarith
  have hzε : z < ε := hz ▸ by have := min_le_left ε a; linarith
  have hza : z < a := hz ▸ by have := min_le_right ε a; linarith
  have hneg : ∀ n, ∃ φ ∈ Ioo 0 z, Tres (u n) φ z = 0 ∧ Nres (u n) φ z < 0 := fun n =>
    neg_below_root (hpu n).1.1 (hpu n).1.2.le hz0 (hzε.trans_le (hpu n).2)
  choose φ hφ hTφ hNφ using hneg
  obtain ⟨φ', hφ', σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (fun n => Ioo_subset_Icc_self (hφ n) : ∀ n, φ n ∈ Icc 0 z)
  have hu' : Tendsto (u ∘ σ) atTop (𝓝 φStar) :=
    (tendsto_nhdsWithin_iff.mp hu).1.comp hσ.tendsto_atTop
  have hθ := φStar_pos'
  have hθ2 := φStar_lt_pi_div_two'
  have hmem : ((φStar, φ', z) : ℝ × ℝ × ℝ) ∈ Dom :=
    ⟨hθ, by linarith [pi_pos], hφ'.1, hφ'.2, by linarith, by linarith [hφ'.2]⟩
  have hq : Tendsto (fun k => ((u (σ k), φ (σ k), z) : ℝ × ℝ × ℝ)) atTop
      (𝓝[Dom] (φStar, φ', z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu'.prodMk_nhds (hlim.prodMk_nhds tendsto_const_nhds),
      Eventually.of_forall fun k => ?_⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := hpu (σ k)
    obtain ⟨h3, h4⟩ := hφ (σ k)
    exact ⟨by linarith, by linarith [pi_pos], h3.le, h4.le, by linarith, by linarith⟩
  have hT := (continuousOn_Tres_Dom _ hmem).tendsto.comp hq
  have hN := (continuousOn_Nres_Dom _ hmem).tendsto.comp hq
  have hT0 : Tres φStar φ' z = 0 := by
    refine tendsto_nhds_unique hT ?_
    have : (fun q : ℝ × ℝ × ℝ => Tres q.1 q.2.1 q.2.2) ∘
        (fun k => ((u (σ k), φ (σ k), z) : ℝ × ℝ × ℝ)) = fun _ => 0 := by
      funext k; exact hTφ (σ k)
    rw [this]; exact tendsto_const_nhds
  have hN0 : Nres φStar φ' z ≤ 0 :=
    le_of_tendsto' hN fun k => (hNφ (σ k)).le
  linarith [hloc z ⟨hz0, hza⟩ φ' hφ' hT0]

/-- **Theorem 10.5.1, the limit at `φ*`**: the cuts tend to `(0, 0)` as `θ ↓ φ*`. -/
theorem cutsTendToZero : CutsTendToZero := by
  have h2 := tendsto_cuts_snd
  have hbr := eventually_mem_branch
  have h1 : Tendsto (fun θ => (cuts θ).1) (𝓝[>] φStar) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
    · filter_upwards [hbr] with θ hθ
      obtain ⟨h1, h2, -⟩ := cutRoot_cuts hθ.1 hθ.2.le
      linarith
  exact h1.prodMk_nhds h2

/-- **`FiveAreaLimitLeft`**, unconditionally. -/
theorem fiveAreaLimitLeft : FiveAreaLimitLeft := fiveAreaLimitLeft_of_cuts cutsTendToZero

end AngledSofa.AcuteMono
