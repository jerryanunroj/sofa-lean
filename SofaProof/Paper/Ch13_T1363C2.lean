import SofaProof.Paper.Ch13_T1363C1
import SofaProof.Paper.Ch13_T1363C2Gap

/-!
# Theorem 13.6.3(a): the five-phase family "fails to be `C²` at `θ₁`"

Theorem 13.6.3(a) ends with "The map is piecewise real analytic and fails to be `C²` at `θ₁`."
The map is `fiveBranch` (`Ch13_T1363C1.lean`, in the order `(φ, ψ, λ)`). We prove
`not_contDiffAt_two_θ₁ : ¬ ContDiffAt ℝ 2 fiveBranch θ₁`: there is no neighborhood of the
switch `θ₁` on which the family is twice continuously differentiable (`θ₁` is an interior point
of `[π/2, θ₂]`, so this is a statement about the family itself, not about values outside its
domain). In particular `fiveBranch` is not `C²` on `[π/2, θ₂]` (`not_contDiffOn_two`).

The proof is the one printed at the end of Section 16.4.3. Let `I_O` be the obtuse sine
residual (`momentIO`), a `C²` function of `p = (θ, φ, ψ, λ)` (`T1363C2.contDiffAt_MIO_two`).
* On the obtuse side `θ ≥ θ₁` the branch solves the obtuse system, so `I_O` vanishes identically
  along it ("`I_O` vanishes identically on the obtuse side").
* On the Gerver side `θ < θ₁` the branch solves the Gerver system, and there
  `I_O = I_O - I_G ≥ (m b / 2)(L - d)²` with `L - d = θ - 2ψ` (`T1363C2.gap_lower`; the paper's
  expansion `I_O = (1 - w) sin M/(4s) (L - d)² + o((L - d)²)`, whose coefficient is positive
  because `w < 1`, condition (P2) of Theorem 13.5.4 at the switch).
* `L - d` has a simple zero at `θ₁` along the Gerver branch ("`L - d` has a simple zero along the
  Gerver branch"): its derivative there is `1 - 2ψ'(θ₁) < 0`, since the `ψ`-slope of the branch
  exceeds `1/2` (`InterfaceTransversal'`, Section 16.4.3, `d(L - M)/dk < 0`).
* Hence `I_O` along the branch is `0` to the right of `θ₁` and at least `κ (θ₁ - θ)²` to the
  left. "A `C²` branch would make the second derivative of this composition continuous, which is
  impossible" (`not_contDiffAt_two_of`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363C2

open Real Set Filter Topology

/-- **A `C²` function cannot vanish on one side and grow quadratically on the other.** If
`h = 0` on `[x, x + ε)` and `h(y) ≥ κ (x - y)²` on `(x - ε, x)` with `κ > 0`, then `h` is not
`C²` at `x`. -/
theorem not_contDiffAt_two_of {h : ℝ → ℝ} {x κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ᶠ y in 𝓝[≥] x, h y = 0) (hl : ∀ᶠ y in 𝓝[<] x, κ * (x - y) ^ 2 ≤ h y) :
    ¬ ContDiffAt ℝ 2 h x := by
  intro hC
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt] at hC
  obtain ⟨f', ⟨u, hu, hf⟩, hf'⟩ := hC
  set g : ℝ → ℝ := fun y => f' y 1 with hgdef
  have hgC : ContDiffAt ℝ (1 : ℕ) g x := hf'.clm_apply contDiffAt_const
  have hgd : DifferentiableAt ℝ g x := hgC.differentiableAt (by norm_num)
  have hd : ∀ y ∈ u, HasDerivAt h (g y) y := fun y hy => (hf y hy).hasDerivAt
  have hx0 : h x = 0 := hr.self_of_nhdsWithin self_mem_Ici
  -- `h = 0` on `[x, x + ε)`
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one x)).mp hr
  have hε' : x < ε := hε
  -- `g = h' = 0` on `[x, x + ε) ∩ u`
  have hgx : g x = 0 := by
    have h1 : HasDerivWithinAt h (g x) (Ici x) x := (hd x (mem_of_mem_nhds hu)).hasDerivWithinAt
    have h2 : HasDerivWithinAt h 0 (Ici x) x :=
      (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq hr hx0
    exact (uniqueDiffWithinAt_Ici x).eq_deriv _ h1 h2
  have hgr : ∀ᶠ y in 𝓝[≥] x, g y = 0 := by
    have hu' : ∀ᶠ y in 𝓝[≥] x, y ∈ u := nhdsWithin_le_nhds hu
    have hε' : ∀ᶠ y in 𝓝[≥] x, y < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε')
    filter_upwards [hu', hε', self_mem_nhdsWithin] with y hyu hyε hyx
    rcases eq_or_lt_of_le (show x ≤ y from hyx) with e | e
    · rw [← e]; exact hgx
    · have h1 := hd y hyu
      have h2 : HasDerivAt h 0 y := by
        refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds e hyε] with z hz
        exact hεs ⟨hz.1.le, hz.2⟩
      exact h1.unique h2
  have hg0 : HasDerivAt g 0 x := by
    have h1 : HasDerivWithinAt g (deriv g x) (Ici x) x := hgd.hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt g 0 (Ici x) x :=
      (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq hgr hgx
    have e := (uniqueDiffWithinAt_Ici x).eq_deriv _ h1 h2
    rw [← e]; exact hgd.hasDerivAt
  -- `|g z| ≤ (κ/2) |z - x|` near `x`
  have hsmall := (hasDerivAt_iff_isLittleO.mp hg0).def (half_pos hκ)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp (hsmall.and hu)
  -- a point `y < x` close to `x`
  obtain ⟨y, hyl, hyI⟩ := (hl.and (Ioo_mem_nhdsLT (show x - δ < x by linarith))).exists
  have hyx : y < x := hyI.2
  have hbound : ∀ z ∈ Icc y x, dist z x < δ := fun z hz => by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hz.1, hz.2, hyI.1]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := h) (f' := g)
    (C := κ / 2 * (x - y)) (a := y) (b := x)
    (fun z hz => (hd z (hδs (hbound z hz)).2).hasDerivWithinAt)
    (fun z hz => by
      have h1 := (hδs (hbound z (Ico_subset_Icc_self hz))).1
      simp only [hgx, sub_zero, smul_zero, Real.norm_eq_abs] at h1
      rw [Real.norm_eq_abs]
      refine h1.trans ?_
      rw [abs_of_nonpos (by linarith [hz.2])]
      exact mul_le_mul_of_nonneg_left (by linarith [hz.1]) (half_pos hκ).le)
    x ⟨hyx.le, le_rfl⟩
  rw [hx0, zero_sub, norm_neg, Real.norm_eq_abs] at hmvt
  have hpos : 0 < (x - y) ^ 2 := by have : 0 < x - y := by linarith
                                    positivity
  have := le_abs_self (h y)
  nlinarith

end AngledSofa.Paper.T1363C2

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology AngledSofa.ObtuseFive AngledSofa.Paper.T1363C2

local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The interface root `p₁ = (θ₁, c(θ₁))` lies in the strip `SP`. -/
theorem p₁_mem_SP : p₁ ∈ SP := Ico_sub_W θ₁_mem

/-- **Condition (P2) at the switch, `w < 1`**: the forcing `F = (1 - w)/2` of the arm gap is
positive at `p₁`, at the middle `θ₁/2` of the (degenerate) middle piece. -/
theorem gapF_p₁_pos : 0 < gapF p₁ (θ₁ / 2) := by
  have hθ : θ₁ ∈ Ioo (π / 2) θ₂ := ⟨pi_div_two_lt_θ₁, θ₁_lt_θ₂⟩
  set c := obtuseFivePhaseConstants θ₁ with hc
  have hroot : obtuseTriple θ₁ (c.1, c.2.1, c.2.2) := root_of θ₁_mem
  have hP := (FiveSofa.fiveValidity_of obtuseFiveInputs.fiveBoundsAll θ₁ hθ c hroot).P2b
  have hr := root_θ₁
  have hψ : c.2.1 = θ₁ / 2 := ψ_θ₁
  have hmem : θ₁ / 2 ∈ Icc c.1 (θ₁ - c.2.1) := ⟨by linarith [hr.2.2.1], by rw [hψ]; ring_nf; rfl⟩
  have hf := FiveSofa.arm_phaseII hroot hmem
  have hs : 0 < sin θ₁ := sin_pos_W (Ico_sub_W θ₁_mem)
  rw [FiveSofa.Fa, hf, div_lt_one hs] at hP
  have e : gapF p₁ (θ₁ / 2) =
      (sin θ₁ + tan (θ₁ / 2) - fMid θ₁ c.1 c.2.2 (θ₁ / 2)) / (2 * sin θ₁) := by
    simp only [gapF, p₁]
    field_simp
    ring
  rw [e]
  exact div_pos (by linarith) (by positivity)

/-- **The `ψ`-slope of the branch at the switch exceeds `1/2`** (Section 16.4.3,
`d(L - M)/dk < 0`), from the repository's proof of `InterfaceTransversal'`. -/
theorem slope_gt_half : 1 / 2 < (implDeriv PhiG 1).2.1 := by
  have hT : InterfaceTransversal' :=
    ObtuseFive.interfaceTransversal'_of_gap
      (FiveSofa.L1623.interfaceGapCrossingO_of_gain (FiveSofa.L1621.gainAtInterface_of
        FiveSofa.L1621.lem1621 FiveSofa.L1621.endpointFormula1621 FiveSofa.L1621.cheb1613
        FiveSofa.L1621.chord1622 FiveSofa.L1621.phase1623 FiveSofa.L1621.kLmL1608))
  have h := (hT θ₁ θ₁_mem (obtuseFivePhaseConstants θ₁) root_θ₁ ψ_θ₁).2.2.2
  rw [implDeriv_eq]
  exact h

local notation "cc" => obtuseFivePhaseConstants

/-- **`I_O` vanishes identically on the obtuse side** of the switch. -/
theorem MIO_right : ∀ᶠ y in 𝓝[≥] θ₁, momentIO y (cc y).1 (cc y).2.1 (cc y).2.2 = 0 := by
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds θ₁_lt_θ₂), self_mem_nhdsWithin] with y hy2 hy1
  have hO := phiO_of_root ⟨pi_div_two_lt_θ₁.le.trans hy1, hy2⟩ (obtuseRoot_of ⟨hy1, hy2.le⟩ hy2)
  exact congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hO

/-- **`L - d = θ - 2ψ` has a simple zero at `θ₁`** along the Gerver branch: it grows at least
linearly to the left of `θ₁`. -/
theorem simple_zero : ∃ a > 0, ∀ᶠ y in 𝓝[<] θ₁, a * (θ₁ - y) ≤ y - 2 * (cc y).2.1 := by
  have hG1 : ∀ p ∈ SP, ContDiffAt ℝ 1 PhiG p := fun p hp =>
    contDiffOn_PhiG.contDiffAt (isOpen_SP.mem_nhds hp)
  obtain ⟨g₁, -, hd₁, he₁⟩ := interface_left one_ne_zero hG1
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - 2 * (implDeriv PhiG 1).2.1 := ⟨_, rfl⟩
  have hdneg : d < 0 := by rw [hd]; linarith [slope_gt_half]
  have hq : HasDerivAt (fun θ => θ - 2 * (g₁ θ).2.1) d θ₁ := by
    have h1 := hd₁.snd.fst.hasDerivAt
    exact ((hasDerivAt_id θ₁).sub (h1.const_mul 2)).congr_deriv (by simp [hd])
  have hq0 : θ₁ - 2 * (g₁ θ₁).2.1 = 0 := by
    rw [← he₁.self_of_nhdsWithin (le_refl θ₁), ψ_θ₁]; ring
  have hqlo : ∀ᶠ y in 𝓝 θ₁, |y - 2 * (g₁ y).2.1 - (θ₁ - 2 * (g₁ θ₁).2.1) - (y - θ₁) * d|
      ≤ -d / 2 * |y - θ₁| := by
    have := (hasDerivAt_iff_isLittleO.mp hq).def (by linarith : 0 < -d / 2)
    filter_upwards [this] with y hy
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hy
  refine ⟨-d / 2, by linarith, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hqlo, self_mem_nhdsWithin,
    he₁.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)] with y hyq hy hyg
  have hy' : y < θ₁ := hy
  rw [hyg]
  rw [hq0, abs_of_neg (by linarith : y - θ₁ < 0)] at hyq
  have := (abs_le.mp hyq).1
  nlinarith

/-- **The uniform bounds on the middle piece**: near `p₁`, the forcing `F` is at least half its
value `(1 - w)/2 > 0` at the switch, and `sin(x - φ)` at least half of `sin M > 0`. -/
theorem uniform_bounds : ∃ ε > 0, ∀ y : ℝ, dist ((y, cc y) : P) p₁ < ε / 2 →
    ∀ x ∈ Icc (cc y).2.1 (y - (cc y).2.1),
      gapF p₁ (θ₁ / 2) / 2 ≤ gapF (y, cc y) x ∧
        sin (θ₁ / 2 - (cc θ₁).1) / 2 ≤ sin (x - (cc y).1) := by
  have hw₁mem : ((p₁, θ₁ / 2) : P × ℝ) ∈ SP ×ˢ (univ : Set ℝ) := ⟨p₁_mem_SP, trivial⟩
  have hF₀ : 0 < gapF p₁ (θ₁ / 2) := gapF_p₁_pos
  have hb₀ : 0 < sin (θ₁ / 2 - (cc θ₁).1) := by
    have hr := root_θ₁
    have hπ : θ₁ < π := by linarith [(Ico_sub_W θ₁_mem).2, pi_pos]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hr.2.2.1, ψ_θ₁]) (by linarith [hr.1, pi_pos])
  have hFc : ContinuousAt (fun w : P × ℝ => gapF w.1 w.2) (p₁, θ₁ / 2) :=
    continuousOn_gapF.continuousAt (isOpen_SPx.mem_nhds hw₁mem)
  have hsc : ContinuousAt (fun w : P × ℝ => sin (w.2 - w.1.2.1)) (p₁, θ₁ / 2) := by fun_prop
  have e1 := hFc.eventually (Ioi_mem_nhds (half_lt_self hF₀))
  have e2 := hsc.eventually (Ioi_mem_nhds (half_lt_self hb₀))
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  refine ⟨ε, hε, fun y hyc x hx => ?_⟩
  have hdist := hyc
  rw [Prod.dist_eq] at hdist
  have hθd : |y - θ₁| < ε / 2 := by
    have := (le_max_left _ _).trans_lt hdist
    rwa [Real.dist_eq] at this
  have hψd : |(cc y).2.1 - θ₁ / 2| < ε / 2 := by
    have h1 := (le_max_right _ _).trans_lt hdist
    rw [Prod.dist_eq] at h1
    have h2 := (le_max_right _ _).trans_lt h1
    rw [Prod.dist_eq] at h2
    have h3 := (le_max_left _ _).trans_lt h2
    rw [Real.dist_eq] at h3
    have e : p₁.2.2.1 = θ₁ / 2 := ψ_θ₁
    rw [e] at h3
    exact h3
  have hxd : |x - θ₁ / 2| < ε := by
    rw [abs_lt] at hθd hψd ⊢
    constructor <;> linarith [hx.1, hx.2]
  have hw : dist ((((y, cc y) : P), x) : P × ℝ) (p₁, θ₁ / 2) < ε := by
    rw [Prod.dist_eq]
    refine max_lt (hyc.trans (half_lt_self hε)) ?_
    rw [Real.dist_eq]; exact hxd
  have := hεs hw
  exact ⟨this.1.le, this.2.le⟩

/-- **`I_O` grows quadratically on the Gerver side** of the switch. -/
theorem MIO_left : ∃ κ > 0, ∀ᶠ y in 𝓝[<] θ₁,
    κ * (θ₁ - y) ^ 2 ≤ momentIO y (cc y).1 (cc y).2.1 (cc y).2.2 := by
  obtain ⟨a, ha, hqa⟩ := simple_zero
  obtain ⟨ε, hε, hεs⟩ := uniform_bounds
  have hF₀ : 0 < gapF p₁ (θ₁ / 2) := gapF_p₁_pos
  have hb₀ : 0 < sin (θ₁ / 2 - (cc θ₁).1) := by
    have hr := root_θ₁
    have hπ : θ₁ < π := by linarith [(Ico_sub_W θ₁_mem).2, pi_pos]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hr.2.2.1, ψ_θ₁]) (by linarith [hr.1, pi_pos])
  obtain ⟨m, hm, hmdef⟩ : ∃ m, 0 < m ∧ m = gapF p₁ (θ₁ / 2) / 2 := ⟨_, half_pos hF₀, rfl⟩
  obtain ⟨b, hb, hbdef⟩ : ∃ b, 0 < b ∧ b = sin (θ₁ / 2 - (cc θ₁).1) / 2 :=
    ⟨_, half_pos hb₀, rfl⟩
  have hcont : ContinuousAt (fun θ => ((θ, cc θ) : P)) θ₁ :=
    continuousAt_id.prodMk (continuousAt_consts ⟨pi_div_two_lt_θ₁, θ₁_lt_θ₂⟩)
  have hclose : ∀ᶠ y in 𝓝 θ₁, dist ((y, cc y) : P) p₁ < ε / 2 :=
    hcont.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  refine ⟨m * b / 2 * a ^ 2, by positivity, ?_⟩
  filter_upwards [hqa, nhdsWithin_le_nhds hclose, Ioo_mem_nhdsLT pi_div_two_lt_θ₁]
    with y hyq hyc hy
  have hyI : y ∈ Ico (π / 2) θ₂ := ⟨hy.1.le, hy.2.trans θ₁_lt_θ₂⟩
  have hr := gerverRoot_of ⟨hy.1.le, hy.2⟩
  have hPG : PhiG (y, cc y) = 0 :=
    (obtuseTriple_iff_G hyI ⟨hr.1, hr.2.1, hr.2.2.1⟩).mp (root_of hyI)
  have hJ : JG (y, cc y) = 0 := congrArg Prod.fst hPG
  have hMIG : MIG (y, cc y) = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hPG
  have hW := Ico_sub_W hyI
  have hbd := hεs y hyc
  have hlow := gap_lower (p := ((y, cc y) : P)) hy.1 (by linarith [hW.2, pi_pos])
    hJ (by linarith [hr.2.2.1]) hm hb
    (fun x hx => hmdef ▸ (hbd x hx).1) (fun x hx => hbdef ▸ (hbd x hx).2)
  have hlow' : m * b / 2 * (y - 2 * (cc y).2.1) ^ 2 ≤
      momentIO y (cc y).1 (cc y).2.1 (cc y).2.2 := by
    have e : MIG ((y, cc y) : P) = 0 := hMIG
    have := hlow
    rw [e, sub_zero] at this
    exact this
  have hq2 : a ^ 2 * (θ₁ - y) ^ 2 ≤ (y - 2 * (cc y).2.1) ^ 2 := by
    have h0 : 0 ≤ a * (θ₁ - y) := mul_nonneg ha.le (by linarith [hy.2])
    calc a ^ 2 * (θ₁ - y) ^ 2 = (a * (θ₁ - y)) ^ 2 := by ring
      _ ≤ (y - 2 * (cc y).2.1) ^ 2 := pow_le_pow_left₀ h0 hyq 2
  have hmb : 0 ≤ m * b / 2 := by positivity
  calc m * b / 2 * a ^ 2 * (θ₁ - y) ^ 2 = m * b / 2 * (a ^ 2 * (θ₁ - y) ^ 2) := by ring
    _ ≤ m * b / 2 * (y - 2 * (cc y).2.1) ^ 2 := mul_le_mul_of_nonneg_left hq2 hmb
    _ ≤ _ := hlow'

/-- **Theorem 13.6.3(a), "fails to be `C²` at `θ₁`"**: the five-phase family `θ ↦ (φ, ψ, λ)(θ)`
is not twice continuously differentiable at the switch `θ₁` (on any neighborhood of it). -/
theorem not_contDiffAt_two_θ₁ : ¬ ContDiffAt ℝ 2 fiveBranch θ₁ := by
  intro hC
  have hnear : ∀ᶠ y in 𝓝 θ₁, fiveBranch y = cc y := by
    filter_upwards [Iio_mem_nhds θ₁_lt_θ₂] with y hy
    exact fiveBranch_of_lt hy
  have hP : ContDiffAt ℝ 2 (fun θ => ((θ, fiveBranch θ) : P)) θ₁ := contDiffAt_id.prodMk hC
  have hSP : ((θ₁, fiveBranch θ₁) : P) ∈ SP := Ico_sub_W θ₁_mem
  have hh : ContDiffAt ℝ 2 (fun θ => momentIO θ (fiveBranch θ).1 (fiveBranch θ).2.1
      (fiveBranch θ).2.2) θ₁ := by
    have := (contDiffAt_MIO_two hSP).comp θ₁ hP
    exact this
  obtain ⟨κ, hκ, hl⟩ := MIO_left
  refine not_contDiffAt_two_of hκ ?_ ?_ hh
  · filter_upwards [MIO_right, nhdsWithin_le_nhds hnear] with y h1 h2
    rw [h2]; exact h1
  · filter_upwards [hl, nhdsWithin_le_nhds hnear] with y h1 h2
    rw [h2]; exact h1

/-- **Theorem 13.6.3(a)**: the five-phase family is not `C²` on `[π/2, θ₂]`. -/
theorem not_contDiffOn_two : ¬ ContDiffOn ℝ 2 fiveBranch (Icc (π / 2) θ₂) := fun h =>
  not_contDiffAt_two_θ₁ (h.contDiffAt (Icc_mem_nhds pi_div_two_lt_θ₁ θ₁_lt_θ₂))

end AngledSofa.Paper.T1363
