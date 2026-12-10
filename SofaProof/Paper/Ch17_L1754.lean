import SofaProof.Obtuse.PartialII.Thm1852Area
import SofaProof.Obtuse.PatternII.LossRescale
import SofaProof.Paper.Ch09_L932W
import SofaProof.Paper.Ch17_P1761c

/-!
# Lemma 17.5.4 (The right boundary in support data), as printed

**Lemma 17.5.4.** Let `0 < b_* ≤ γ` and suppose a full-height cap is cut out in `H` by the two
families of support lines for `0 ≤ t ≤ b_*`. Let `V` be the intersection of the support lines with
normals `e₂(b_*)` and `e₁(0)`. Choose `P` on the lower horizontal line and `Q` on the upper
horizontal line with `e₁(b_*) · Q = a(b_*)`. The path from `P` horizontally to the right boundary,
up that boundary and horizontally to `Q` has signed area `I_{e₂}(b; P, V) + I_{e₁}(a; V, Q)` (17.15).
In particular, for `b_* = γ`, `Q_II(K) = J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))`. This gives
the continuous extension of (17.13) to `W^{1,2}` data satisfying the same endpoint conditions.

## Conventions

* `π/2 < θ < π`, `γ = π − θ`; the frame `e₁, e₂, v₁, v₂` of Section 17.1 (`Obtuse.e1`, ...).
* A full-height cap cut out by the support lines for `0 ≤ t ≤ b_*` is `IsCapK θ κ K` with
  `κ = b_*` (Definition 18.3.1; for `κ = γ` it is a cap of full height, Definition 17.1.2).
* `I_{e_i}` is (9.1) (`lemma932I`, Lemma 9.3.2) on the normal interval `e_i(t)`, `0 ≤ t ≤ b_*`:
  `e₂(t) = u_{t − π/2}` and `e₁(t) = u_{θ − π/2 + t}` (`Ie2`, `Ie1`; in the time variable,
  `Ie2_eq`, `Ie1_eq`).
* `J` of a curve `p = (p₁, p₂)` on `[α, β]` is `½ ∫ p × p′` (`curveJab`), `J` of a segment is
  `½ P × Q` (`Acute.segJ`). The right boundary is the curve `h ↦ (x_K(h), h)`, `−½ ≤ h ≤ ½`, and
  the path of the lemma is `rbPathJ K P Q`.
* `W^{1,2}` data: as in `Ch09_L932W.lean`, data are Lipschitz (`LipI`), a dense subspace of
  `W^{1,2}`. The new expression `J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))` for data `d = (a, b)`
  is `Qsupp θ a b`.

## Main results

* `lemma1754`: (17.15), for every `0 < b_* ≤ γ`, every `P` on the lower line and every `Q` on the
  upper line with `e₁(b_*) · Q = a(b_*)`, and `V` the intersection point (`existsUnique_tip`).
* `lemma1754_gamma`: `Q_II(K) = J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))` for a cap of full
  height.
* The extension of (17.13): `Qd_eq_Qsupp` (for `C²` data with `a(γ) = b(0) = ½`, the signed area
  `Q(d)` of (17.13), `Lem1751.Qd`, equals the new expression), `QII_eq_Qsupp` (on caps it is `Q_II`),
  `Qsupp_eq_EII` (for Lipschitz data it is the support form `EII` of Proposition 17.6.1(c)).

## Proof

As printed. The right boundary is the graph of the concave function `x_K`; it is continuous on
`[−½, ½]` (`continuousOn_xK`), differentiable a.e., and its right derivative is integrable
(`intervalIntegrable_rd`), so integration by parts gives `J(x_K) = ∫ x_K − ¼(x_K(½) + x_K(−½))`
(`curveJab_rightBdry`) and the path has `J = ∫ x_K − ¼ (P₁ + Q₁)` (`rbPathJ_eq`). The area
`∫ x_K` in support data is `SupportII.integral_xK` (`b_* = γ`, truncation far to the left and
the support area formula) and `PartialQ.integral_xK_kappa` (`b_* < γ`, where `Q = P⁺` is the
upper right vertex). For the full turn take `P = q(γ)`, `Q = q(0)` and close with `q`.
-/

noncomputable section

namespace AngledSofa.Paper.L1754

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Obtuse
open scoped RealInnerProductSpace Interval NNReal

/-- `J(p) = ½ ∫_α^β p × p′` for a curve `p = (p₁, p₂)` on `[α, β]`. -/
def curveJab (α β : ℝ) (p1 p2 : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ t in α..β, (p1 t * deriv p2 t - p2 t * deriv p1 t)

section XK

variable {θ : ℝ} {K : Set ℝ²} (hK : IsCapII θ K) (hθ : 0 ≤ θ) (hFH : IsFullHeight K)
include hK hθ hFH

theorem xK_eventually_lt {e c : ℝ} (hc : xK K e < c) :
    ∀ᶠ h in 𝓝[Icc (-(1 / 2) : ℝ) (1 / 2)] e, xK K h < c := by
  have hcl : IsClosed {h : ℝ | !₂[c, h] ∈ K} := hK.isClosed.preimage (by fun_prop)
  have hne : e ∉ {h : ℝ | !₂[c, h] ∈ K} := fun hm => by
    have := Crossings.le_xK hK hm
    simp at this
    linarith
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hne)] with h hh hh'
  by_contra hle
  push Not at hle
  apply hh'
  have := hK.sub_mem hθ (Crossings.xK_mem hK hθ hFH hh) (r := xK K h - c) (sub_nonneg.2 hle)
  show !₂[c, h] ∈ K
  convert this using 1
  ext i; fin_cases i <;> simp

/-- The chord bound `x_K(h) ≥ (h + ½) x_K(½) + (½ − h) x_K(−½)` (concavity). -/
theorem chord_le_xK {h : ℝ} (hh : h ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    (h + 1 / 2) * xK K (1 / 2) + (1 / 2 - h) * xK K (-(1 / 2)) ≤ xK K h := by
  have hc := (Crossings.concaveOn_xK hK hθ hFH).2
    (show (1 / 2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩)
    (show (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩)
    (show (0 : ℝ) ≤ h + 1 / 2 by linarith [hh.1]) (show (0 : ℝ) ≤ 1 / 2 - h by linarith [hh.2])
    (by ring)
  simp only [smul_eq_mul] at hc
  rwa [show (h + 1 / 2) * (1 / 2) + (1 / 2 - h) * -(1 / 2) = h by ring] at hc

/-- `x_K` is continuous on the closed interval `[−½, ½]`. -/
theorem continuousOn_xK : ContinuousOn (xK K) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  have hIoo : ContinuousOn (xK K) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    ((Crossings.concaveOn_xK hK hθ hFH).subset Ioo_subset_Icc_self (convex_Ioo _ _)).continuousOn
      isOpen_Ioo
  intro e he
  by_cases hi : e ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  · exact (hIoo.continuousAt (Ioo_mem_nhds hi.1 hi.2)).continuousWithinAt
  have hend : e = -(1 / 2) ∨ e = 1 / 2 := by
    rcases he with ⟨h1, h2⟩
    by_contra hne
    push Not at hne
    exact hi ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩
  set ch : ℝ → ℝ := fun h => (h + 1 / 2) * xK K (1 / 2) + (1 / 2 - h) * xK K (-(1 / 2))
  have hche : ch e = xK K e := by
    rcases hend with rfl | rfl <;> norm_num [ch]
  have hchc : Continuous ch := by fun_prop
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => xK_eventually_lt hK hθ hFH hc⟩
  have hev : ∀ᶠ h in 𝓝[Icc (-(1 / 2) : ℝ) (1 / 2)] e, c < ch h := by
    have := (hchc.tendsto e).eventually (lt_mem_nhds (hche ▸ hc : c < ch e))
    exact nhdsWithin_le_nhds this
  filter_upwards [hev, self_mem_nhdsWithin] with h h1 h2
  exact h1.trans_le (chord_le_xK hK hθ hFH h2)

/-- `x_K` is differentiable almost everywhere on `(−½, ½)` (Lipschitz on every smaller ball). -/
theorem ae_differentiableAt_xK :
    ∀ᵐ h, h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → DifferentiableAt ℝ (xK K) h := by
  obtain ⟨x₀, M, hb⟩ := Crossings.xK_bounds hK hθ hFH
  have hball : Metric.ball (0 : ℝ) (1 / 2) = Ioo (-(1 / 2)) (1 / 2) := by
    rw [Real.ball_eq_Ioo]; norm_num
  have hconc : ConcaveOn ℝ (Metric.ball (0 : ℝ) (1 / 2)) (xK K) := by
    rw [hball]
    exact (Crossings.concaveOn_xK hK hθ hFH).subset Ioo_subset_Icc_self (convex_Ioo _ _)
  have hM : ∀ a, dist a 0 < 1 / 2 → |xK K a| ≤ |x₀| + |M| := fun a ha => by
    have hin : a ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      rw [Real.dist_eq, sub_zero, abs_lt] at ha; exact ⟨ha.1.le, ha.2.le⟩
    obtain ⟨k1, k2⟩ := hb a hin
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x₀, le_abs_self M, abs_nonneg x₀, abs_nonneg M]
  have hlip : ∀ n : ℕ, ∀ᵐ h, h ∈ Metric.ball (0 : ℝ) (1 / 2 - 1 / ((n : ℝ) + 3)) →
      DifferentiableWithinAt ℝ (xK K) (Metric.ball (0 : ℝ) (1 / 2 - 1 / ((n : ℝ) + 3))) h :=
    fun n => (hconc.lipschitzOnWith_of_abs_le (by positivity) hM).ae_differentiableWithinAt_of_mem_real
  filter_upwards [ae_all_iff.2 hlip] with h hh hIoo
  have habs : |h| < 1 / 2 := abs_lt.2 ⟨hIoo.1, hIoo.2⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 habs)
  have hn' : 1 / ((n : ℝ) + 3) < 1 / 2 - |h| := by
    refine lt_of_le_of_lt ?_ hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmem : h ∈ Metric.ball (0 : ℝ) (1 / 2 - 1 / ((n : ℝ) + 3)) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  exact (hh n hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)

/-- The right derivative of `x_K` in the interior. -/
theorem hasDerivWithinAt_rd {h : ℝ} (hh : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivWithinAt (xK K) (derivWithin (xK K) (Ioi h) h) (Ioi h) h := by
  have hcv := (Crossings.concaveOn_xK hK hθ hFH).neg
  have hint : h ∈ interior (Icc (-(1 / 2) : ℝ) (1 / 2)) := by rwa [interior_Icc]
  have := (hcv.differentiableWithinAt_Ioi_of_mem_interior hint).neg
  simp only [neg_neg] at this
  exact this.hasDerivWithinAt

theorem antitoneOn_rd :
    AntitoneOn (fun h => derivWithin (xK K) (Ioi h) h) (Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
  have hcv := (Crossings.concaveOn_xK hK hθ hFH).neg
  have hm := hcv.monotoneOn_rightDeriv
  rw [interior_Icc] at hm
  intro x hx y hy hxy
  have := hm hx hy hxy
  simp only [derivWithin.neg] at this
  linarith

/-- The right derivative of `x_K` is integrable on `[−½, ½]`. -/
theorem intervalIntegrable_rd :
    IntervalIntegrable (fun h => derivWithin (xK K) (Ioi h) h) volume (-(1 / 2)) (1 / 2) := by
  set r := fun h => derivWithin (xK K) (Ioi h) h with hr
  have hc := continuousOn_xK hK hθ hFH
  have h0 : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have ha := antitoneOn_rd hK hθ hFH
  have i1 : IntegrableOn (fun x => r x - r 0) (Ioc (-(1 / 2)) 0) := by
    refine intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun x => xK K x - r 0 * x) ?_ ?_ ?_
    · exact (hc.mono (Icc_subset_Icc le_rfl (by norm_num))).sub (by fun_prop)
    · intro x hx
      have hx' : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
      have := (hasDerivWithinAt_rd hK hθ hFH hx').sub ((hasDerivWithinAt_id x _).const_mul (r 0))
      exact this.congr_deriv (by rw [mul_one])
    · intro x hx
      have hx' : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
      exact sub_nonneg.2 (ha hx' h0 hx.2.le)
  have i2 : IntegrableOn (fun x => r 0 - r x) (Ioc 0 (1 / 2)) := by
    refine intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun x => r 0 * x - xK K x) ?_ ?_ ?_
    · exact (continuousOn_const.mul continuousOn_id).sub
        (hc.mono (Icc_subset_Icc (by norm_num) le_rfl))
    · intro x hx
      have hx' : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hx.1], hx.2⟩
      have := ((hasDerivWithinAt_id x _).const_mul (r 0)).sub (hasDerivWithinAt_rd hK hθ hFH hx')
      exact this.congr_deriv (by rw [mul_one])
    · intro x hx
      have hx' : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hx.1], hx.2⟩
      exact sub_nonneg.2 (ha h0 hx' hx.1.le)
  have j1 : IntegrableOn r (Ioc (-(1 / 2)) 0) := by
    have := i1.add (integrableOn_const (C := r 0) (by simp))
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioc
    simp
  have j2 : IntegrableOn r (Ioc 0 (1 / 2)) := by
    have := (integrableOn_const (C := r 0) (s := Ioc 0 (1 / 2)) (by simp)).sub i2
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioc
    simp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-(1 / 2) : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact j1.union j2

/-- `∫_{−½}^{½} (x_K + h r(h)) dh = ½ (x_K(½) + x_K(−½))`, `r` the right derivative. -/
theorem integral_xK_add :
    ∫ h in (-(1 / 2) : ℝ)..(1 / 2), (xK K h + h * derivWithin (xK K) (Ioi h) h) =
      (1 / 2) * (xK K (1 / 2) + xK K (-(1 / 2))) := by
  have hc := continuousOn_xK hK hθ hFH
  have hii := intervalIntegrable_rd hK hθ hFH
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun h => h * xK K h)
    (by norm_num) (continuousOn_id.mul hc)]
  · ring
  · intro x hx
    have := (hasDerivWithinAt_id x (Ioi x)).mul (hasDerivWithinAt_rd hK hθ hFH hx)
    exact this.congr_deriv (by simp only [id, one_mul])
  · refine IntervalIntegrable.add ?_ ?_
    · exact hc.intervalIntegrable_of_Icc (by norm_num)
    · exact hii.continuousOn_mul continuousOn_id

/-- The signed area of the right boundary `h ↦ (x_K(h), h)`, traversed upward:
`J = ∫ x_K − ¼ (x_K(½) + x_K(−½))`. -/
theorem curveJab_rightBdry :
    curveJab (-(1 / 2)) (1 / 2) (xK K) (fun h => h) =
      (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) - (1 / 4) * (xK K (1 / 2) + xK K (-(1 / 2))) := by
  have hc := continuousOn_xK hK hθ hFH
  have hii := intervalIntegrable_rd hK hθ hFH
  have hI := integral_xK_add hK hθ hFH
  have hxi : IntervalIntegrable (xK K) volume (-(1 / 2)) (1 / 2) :=
    hc.intervalIntegrable_of_Icc (by norm_num)
  have hri : IntervalIntegrable (fun h => h * derivWithin (xK K) (Ioi h) h) volume
      (-(1 / 2)) (1 / 2) := hii.continuousOn_mul continuousOn_id
  rw [intervalIntegral.integral_add hxi hri] at hI
  have hcong : ∫ h in (-(1 / 2) : ℝ)..(1 / 2), (xK K h * deriv (fun h => h) h - h * deriv (xK K) h)
      = ∫ h in (-(1 / 2) : ℝ)..(1 / 2), (xK K h - h * derivWithin (xK K) (Ioi h) h) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ h ∂(volume : Measure ℝ), h ≠ 1 / 2 := Measure.ae_ne volume _
    filter_upwards [ae_differentiableAt_xK hK hθ hFH, hne] with h hd hne' hh
    rw [uIoc_of_le (by norm_num)] at hh
    have hIoo : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨hh.1, lt_of_le_of_ne hh.2 hne'⟩
    have hD := (hd hIoo).hasDerivAt
    rw [deriv_id'', mul_one, (hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi h))]
  rw [curveJab, hcong, intervalIntegral.integral_sub hxi hri]
  linarith

end XK

/-! ## The functionals `I_{e_i}` of (9.1) on the two normal intervals -/

/-- `I_{e₂}(b; P, Z)`: the functional (9.1) (`lemma932I`) on the normal interval
`e₂(t) = u_{t − π/2}`, `0 ≤ t ≤ κ`, with support data `b(t)`, `Z₀ = P`, `Z_κ = Z`. -/
def Ie2 (κ : ℝ) (b : ℝ → ℝ) (P Z : ℝ²) : ℝ :=
  lemma932I (-(π / 2)) (κ - π / 2) (fun ψ => b (ψ + π / 2)) P Z

/-- `I_{e₁}(a; Z, Q)`: the functional (9.1) (`lemma932I`) on the normal interval
`e₁(t) = u_{θ − π/2 + t}`, `0 ≤ t ≤ κ`, with support data `a(t)`, `Z₀ = Z`, `Z_κ = Q`. -/
def Ie1 (θ κ : ℝ) (a : ℝ → ℝ) (Z Q : ℝ²) : ℝ :=
  lemma932I (θ - π / 2) (θ - π / 2 + κ) (fun ψ => a (ψ - (θ - π / 2))) Z Q

theorem v_sub_pi_div_two (t : ℝ) : v (t - π / 2) = v2 t := by
  ext i; fin_cases i <;> simp [v, v2, u, sin_sub_pi_div_two, cos_sub_pi_div_two]

theorem v_e1 (θ t : ℝ) : v (θ - π / 2 + t) = v1 θ t := by
  rw [show θ - π / 2 + t = θ + t - π / 2 by ring, v1]
  ext i; fin_cases i <;> simp [v, u, sin_sub_pi_div_two, cos_sub_pi_div_two]

/-- `I_{e₂}` in the time variable `t`:
`½ ∫_0^κ (b² − b'²) + ½ (b(κ) Z · v₂(κ) − b(0) P · v₂(0))`. -/
theorem Ie2_eq (κ : ℝ) (b : ℝ → ℝ) (P Z : ℝ²) :
    Ie2 κ b P Z = (1 / 2) * (∫ t in (0 : ℝ)..κ, (b t ^ 2 - deriv b t ^ 2)) +
      (1 / 2) * (b κ * ⟪Z, v2 κ⟫ - b 0 * ⟪P, v2 0⟫) := by
  have hd : ∀ ψ, deriv (fun ψ => b (ψ + π / 2)) ψ = deriv b (ψ + π / 2) := fun ψ =>
    deriv_comp_add_const _ _ _
  rw [Ie2, lemma932I]
  simp only [hd]
  rw [intervalIntegral.integral_comp_add_right (fun t => b t ^ 2 - deriv b t ^ 2) (π / 2),
    v_sub_pi_div_two, show -(π / 2) = 0 - π / 2 by ring, v_sub_pi_div_two]
  simp only [sub_add_cancel]

/-- `I_{e₁}` in the time variable `t`:
`½ ∫_0^κ (a² − a'²) + ½ (a(κ) Q · v₁(κ) − a(0) Z · v₁(0))`. -/
theorem Ie1_eq (θ κ : ℝ) (a : ℝ → ℝ) (Z Q : ℝ²) :
    Ie1 θ κ a Z Q = (1 / 2) * (∫ t in (0 : ℝ)..κ, (a t ^ 2 - deriv a t ^ 2)) +
      (1 / 2) * (a κ * ⟪Q, v1 θ κ⟫ - a 0 * ⟪Z, v1 θ 0⟫) := by
  have hd : ∀ ψ, deriv (fun ψ => a (ψ - (θ - π / 2))) ψ = deriv a (ψ - (θ - π / 2)) := fun ψ =>
    deriv_comp_sub_const _ _ _
  rw [Ie1, lemma932I]
  simp only [hd]
  rw [intervalIntegral.integral_comp_sub_right (fun t => a t ^ 2 - deriv a t ^ 2) (θ - π / 2),
    v_e1, show θ - π / 2 = θ - π / 2 + 0 by ring, v_e1]
  simp only [add_sub_cancel_left, add_zero, sub_self]

/-! ## The path along the right boundary -/

/-- The signed area `J` of the path from `P` (on the lower line) horizontally to the right
boundary, up the right boundary `h ↦ (x_K(h), h)`, and horizontally to `Q` (on the upper line):
`J(P, (x_K(−½), −½)) + J(x_K) + J((x_K(½), ½), Q)`. -/
def rbPathJ (K : Set ℝ²) (P Q : ℝ²) : ℝ :=
  Acute.segJ P !₂[xK K (-(1 / 2)), -(1 / 2)] + curveJab (-(1 / 2)) (1 / 2) (xK K) (fun h => h) +
    Acute.segJ !₂[xK K (1 / 2), 1 / 2] Q

theorem rbPathJ_eq {θ : ℝ} {K : Set ℝ²} (hK : IsCapII θ K) (hθ : 0 ≤ θ) (hFH : IsFullHeight K)
    {P Q : ℝ²} (hP : P 1 = -(1 / 2)) (hQ : Q 1 = 1 / 2) :
    rbPathJ K P Q = (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) - (P 0 + Q 0) / 4 := by
  rw [rbPathJ, curveJab_rightBdry hK hθ hFH, Acute.segJ, Acute.segJ, Acute.cross, Acute.cross]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hP, hQ]
  ring

/-! ## Lemma 17.5.4 -/

theorem inner_v2' (z : ℝ²) (t : ℝ) : ⟪z, v2 t⟫ = z 0 * cos t + z 1 * sin t := by
  rw [inner_eq]; simp [v2, u]

theorem inner_v1' (z : ℝ²) (θ t : ℝ) : ⟪z, v1 θ t⟫ = z 0 * cos (θ + t) + z 1 * sin (θ + t) := by
  rw [inner_eq]; simp [v1, u]

/-- **Lemma 17.5.4 (The right boundary in support data)**, as printed. Let `π/2 < θ < π`,
`γ = π − θ`, `0 < b_* ≤ γ` (here `κ`), and let `K` be a full-height cap cut out in `H` by the two
families of support lines for `0 ≤ t ≤ b_*` (`IsCapK θ κ K`, Definition 18.3.1; for `κ = γ` this is
a cap of full height, Definition 17.1.2). Let `V` be the intersection of the support lines with
normals `e₂(b_*)` and `e₁(0)`, `P` a point of the lower line, and `Q` a point of the upper line with
`e₁(b_*) · Q = a(b_*)`. Then the path from `P` horizontally to the right boundary, up that
boundary and horizontally to `Q` has signed area `I_{e₂}(b; P, V) + I_{e₁}(a; V, Q)` (17.15). -/
theorem lemma1754 {θ κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ ≤ π - θ)
    {K : Set ℝ²} (hK : IsCapK θ κ K) {V P Q : ℝ²} (hV1 : ⟪V, e1 θ 0⟫ = dataA K θ 0)
    (hV2 : ⟪V, e2 κ⟫ = dataB K κ) (hP : P 1 = -(1 / 2)) (hQ : Q 1 = 1 / 2)
    (hQa : ⟪Q, e1 θ κ⟫ = dataA K θ κ) :
    rbPathJ K P Q = Ie2 κ (dataB K) P V + Ie1 θ κ (dataA K θ) V Q := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1
  have hFH := hK.fullHeight
  have hs := Crossings.sinθ_pos h0 h1
  have hc := SupportII.cos_neg' h0 h1
  rw [rbPathJ_eq hI hθ hFH hP hQ, Ie2_eq, Ie1_eq, inner_v2', inner_v2', inner_v1', inner_v1',
    dataB_zero_of_fullHeight hK.subset hFH, hP, hQ]
  rw [PartialQ.inner_e1', add_zero] at hV1
  rw [PartialQ.inner_e2'] at hV2
  rw [PartialQ.inner_e1', hQ] at hQa
  simp only [cos_zero, sin_zero, add_zero, mul_zero, mul_one]
  rcases lt_or_eq_of_le hκ1 with hlt | heq
  · -- `κ < γ`: the vertices `P⁺` and `V` after time `κ` (Theorem 18.5.2's area formula)
    have hX := PartialQ.integral_xK_kappa h0 h1 hκ0 hlt hK
    have hT1 := PartialQ.tipK_e1 (K := K) h0 hκ0 hlt
    have hT2 := PartialQ.tipK_e2 (K := K) h0 hκ0 hlt
    have hPe := PartialQ.PplusK_e1 (K := K) h0 hκ0 hlt
    rw [PartialQ.inner_e1', add_zero] at hT1
    rw [PartialQ.inner_e2'] at hT2
    rw [PartialQ.inner_e1'] at hPe
    have hsk := PartialQ.sin_sub_kappa_pos h0 hκ0 hlt
    have hsa := PartialQ.sin_add_kappa_pos h0 hκ0 hlt
    set T := PartialQ.tipK K θ κ
    set Pp := PartialQ.PplusK K θ κ
    have hPp1 : Pp 1 = 1 / 2 := by simp [Pp, PartialQ.PplusK]
    have hQ0 : Q 0 = Pp 0 := by
      have : (Q 0 - Pp 0) * sin (θ + κ) = 0 := by rw [hPp1] at hPe; linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hsa.ne'
    have hsub : sin (θ - κ) = sin θ * cos κ - cos θ * sin κ := sin_sub θ κ
    have hT0 : V 0 = T 0 := by
      have : (V 0 - T 0) * sin (θ - κ) = 0 := by
        rw [hsub]; linear_combination cos κ * (hV1 - hT1) - cos θ * (hV2 - hT2)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hsk.ne'
    have hT1' : V 1 = T 1 := by
      have : (V 1 - T 1) * sin (θ - κ) = 0 := by
        rw [hsub]; linear_combination sin κ * (hV1 - hT1) - sin θ * (hV2 - hT2)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hsk.ne'
    rw [hX, hQ0, hT0, hT1', hPp1]
    ring
  · -- `κ = γ`: Lemma 17.5.4 for a cap of full height (`SupportII.integral_xK`)
    subst heq
    have hX := SupportII.integral_xK h0 h1 hI hFH
    have haγ := Crossings.dataA_gamma h0 h1 hI hFH
    rw [hX, haγ, show θ + (π - θ) = π by ring, cos_pi, sin_pi, SupportII.gapV]
    rw [sin_pi_sub, cos_pi_sub] at hV2
    rw [← hV1, ← hV2, sin_pi_sub, cos_pi_sub]
    have hc' := hc.ne
    have hs' := hs.ne'
    field_simp
    ring

/-! ## The full turn `b_* = γ` -/

/-- `J(p) = ∫_0^L p₁ p₂' − ½ [p₁ p₂]_0^L` for a Lipschitz curve. -/
theorem curveJab_eq {L : ℝ} (hL : 0 ≤ L) {p1 p2 : ℝ → ℝ} (l1 : Concavity.LipI L p1)
    (l2 : Concavity.LipI L p2) :
    curveJab 0 L p1 p2 =
      (∫ t in (0 : ℝ)..L, p1 t * deriv p2 t) - (1 / 2) * (p1 L * p2 L - p1 0 * p2 0) := by
  have hG : Concavity.LipI L (fun t => p1 t * p2 t) := l1.mul l2
  have hd : ∀ᵐ t, t ∈ Ioo 0 L → HasDerivAt (fun t => p1 t * p2 t)
      (deriv p1 t * p2 t + p1 t * deriv p2 t) t := by
    filter_upwards [l1.ae_diff hL, l2.ae_diff hL] with t h1 h2 ht
    exact (h1 ht).hasDerivAt.mul (h2 ht).hasDerivAt
  have hF := Concavity.ftc hL hG hd
  have i1 : IntervalIntegrable (fun t => p1 t * deriv p2 t) volume 0 L :=
    ((Concavity.BM.of_lip l1).mul (Concavity.BM.deriv l2)).ii hL
  have i2 : IntervalIntegrable (fun t => p2 t * deriv p1 t) volume 0 L :=
    ((Concavity.BM.of_lip l2).mul (Concavity.BM.deriv l1)).ii hL
  have i3 : IntervalIntegrable (fun t => deriv p1 t * p2 t) volume 0 L :=
    ((Concavity.BM.deriv l1).mul (Concavity.BM.of_lip l2)).ii hL
  rw [intervalIntegral.integral_add i3 i1] at hF
  have hc : ∫ t in (0 : ℝ)..L, deriv p1 t * p2 t = ∫ t in (0 : ℝ)..L, p2 t * deriv p1 t := by
    congr 1; funext t; ring
  rw [curveJab, intervalIntegral.integral_sub i1 i2]
  rw [hc] at hF
  linarith

/-- **Lemma 17.5.4 for `b_* = γ`**, as printed: for a cap `K` of full height and the tip `V` (the
intersection of the support lines with normals `e₁(0)` and `e₂(γ)`),
`Q_II(K) = J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))`. -/
theorem lemma1754_gamma {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K)
    (hFH : IsFullHeight K) {V : ℝ²} (hV1 : ⟪V, e1 θ 0⟫ = dataA K θ 0)
    (hV2 : ⟪V, e2 (π - θ)⟫ = dataB K (π - θ)) :
    QII K θ = curveJab 0 (π - θ) (fun t => qII K θ t 0) (fun t => qII K θ t 1) +
      Ie2 (π - θ) (dataB K) (qII K θ (π - θ)) V + Ie1 θ (π - θ) (dataA K θ) V (qII K θ 0) := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hγ : 0 < π - θ := by linarith
  have hKk : IsCapK θ (π - θ) K :=
    ⟨hK.isClosed, hK.convex, hK.nonempty, hK.subset, hK.bddAbove, hK.eq_capII, hFH⟩
  have hq0 := Crossings.q1_zero h0 h1 hK hFH
  have hqγ := Crossings.q1_gamma h0 h1 hK hFH
  have hL := lemma1754 h0 h1 hγ le_rfl hKk hV1 hV2 hqγ hq0 (by
    rw [PartialQ.inner_e1', hq0, Crossings.dataA_gamma h0 h1 hK hFH,
      show θ + (π - θ) = π by ring, sin_pi, cos_pi]
    ring)
  rw [add_assoc, ← hL, rbPathJ_eq hK hθ hFH hqγ hq0,
    curveJab_eq hγ.le (LossRescale.lipI_q h0 h1 hK hFH 0) (LossRescale.lipI_q h0 h1 hK hFH 1),
    hq0, hqγ, QII]
  ring

/-- The tip `V` exists and is unique: the support lines with normals `e₁(0)` and `e₂(κ)` meet in
exactly one point for `0 < κ ≤ γ`. -/
theorem existsUnique_tip {θ κ : ℝ} (h0 : π / 2 < θ) (hκ0 : 0 < κ) (hκ1 : κ ≤ π - θ) (a0 bκ : ℝ) :
    ∃! V : ℝ², ⟪V, e1 θ 0⟫ = a0 ∧ ⟪V, e2 κ⟫ = bκ := by
  have hsk : 0 < sin (θ - κ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsub : sin (θ - κ) = sin θ * cos κ - cos θ * sin κ := sin_sub θ κ
  refine ⟨!₂[(a0 * cos κ - bκ * cos θ) / sin (θ - κ), (a0 * sin κ - bκ * sin θ) / sin (θ - κ)],
    ⟨?_, ?_⟩, fun W ⟨hW1, hW2⟩ => ?_⟩
  · rw [PartialQ.inner_e1', add_zero]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; rw [hsub]; ring
  · rw [PartialQ.inner_e2']; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; rw [hsub]; ring
  · rw [PartialQ.inner_e1', add_zero] at hW1
    rw [PartialQ.inner_e2'] at hW2
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> field_simp <;> rw [hsub]
    · linear_combination cos κ * hW1 - cos θ * hW2
    · linear_combination sin κ * hW1 - sin θ * hW2

/-! ## The support form of `Q` on data, and the extension of (17.13) -/

/-- The inner corner `q = y − w` of data `d = (a, b)` as a point. -/
def qdPt (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ² := !₂[L184.qd1 θ a b t, L184.qd2 θ a b t]

/-- The expression of Lemma 17.5.4 for data `d = (a, b)` on `[0, γ]`:
`J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))`, with `q = y − w` and the tip `V` of the data
(`Lem1751.tipV`). It involves only `a, b, a', b'` on `[0, γ]`, so it is defined for Lipschitz data. -/
def Qsupp (θ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  curveJab 0 (π - θ) (L184.qd1 θ a b) (L184.qd2 θ a b) +
    Ie2 (π - θ) b (qdPt θ a b (π - θ)) (Lem1751.tipV θ a b) +
    Ie1 θ (π - θ) a (Lem1751.tipV θ a b) (qdPt θ a b 0)

theorem qd2_zero {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ} (hb0 : b 0 = 1 / 2) :
    L184.qd2 θ a b 0 = 1 / 2 := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hp := (Crossings.onePlusCos_pos h0 h1).ne'
  simp only [L184.qd2, L184.yL2, sin_zero, cos_zero, add_zero, mul_zero, zero_sub, hb0]
  field_simp
  ring

theorem qd2_gamma {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (haγ : a (π - θ) = 1 / 2) : L184.qd2 θ a b (π - θ) = -(1 / 2) := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hp := (Crossings.onePlusCos_pos h0 h1).ne'
  simp only [L184.qd2, L184.yL2, show θ + (π - θ) = π by ring, sin_pi, cos_pi, sin_pi_sub,
    cos_pi_sub, haγ]
  field_simp
  ring

/-- For Lipschitz data with `a(γ) = b(0) = ½`, the expression of Lemma 17.5.4 equals the
support form `EII` of Proposition 17.6.1(c). -/
theorem Qsupp_eq_EII {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (la : Concavity.LipI (π - θ) a) (lb : Concavity.LipI (π - θ) b) (haγ : a (π - θ) = 1 / 2)
    (hb0 : b 0 = 1 / 2) : Qsupp θ a b = P1761c.EII θ a b := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hc := (SupportII.cos_neg' h0 h1).ne
  have hγ : 0 ≤ π - θ := by linarith
  rw [Qsupp, curveJab_eq hγ (P1851e.lipI_qd1 la lb) (P1851e.lipI_qd2 la lb), qd2_zero h0 h1 hb0,
    qd2_gamma h0 h1 haγ, Ie2_eq, Ie1_eq, P1761c.EII, inner_v2', inner_v2', inner_v1', inner_v1',
    haγ, hb0, SupportII.gapV]
  simp only [qdPt, Lem1751.tipV, Matrix.cons_val_zero, Matrix.cons_val_one, cos_zero, sin_zero,
    add_zero, show θ + (π - θ) = π by ring, cos_pi, sin_pi, cos_pi_sub, sin_pi_sub]
  field_simp
  ring

/-- **The signed-curve assertion** (proof of Lemma 17.5.4): for `C²` data with `a(γ) = b(0) = ½`,
the signed area `Q(d)` of (17.13) equals `J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))`. -/
theorem Qd_eq_Qsupp {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (haγ : a (π - θ) = 1 / 2) (hb0 : b 0 = 1 / 2) :
    Lem1751.Qd θ a b = Qsupp θ a b := by
  rw [P1761c.Qd_eq_EII h0 h1 ha hb haγ hb0, Qsupp_eq_EII h0 h1
    (Concavity.LipI.of_contDiff (ha.of_le (by norm_num)))
    (Concavity.LipI.of_contDiff (hb.of_le (by norm_num))) haγ hb0]

/-- For a cap of full height, `Q_II(K)` is the expression of Lemma 17.5.4 evaluated at the data
`d_K = (a_K, b_K)`. -/
theorem QII_eq_Qsupp {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K)
    (hFH : IsFullHeight K) : QII K θ = Qsupp θ (dataA K θ) (dataB K) := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hc := (SupportII.cos_neg' h0 h1).ne
  have e0 : ∀ t, qII K θ t 0 = L184.qd1 θ (dataA K θ) (dataB K) t := fun t => by
    rw [Identity.qII0_eq]; simp [yII, v1, v2, L184.qd1, L184.yL1, div_eq_inv_mul]
  have f1 : ∀ t, qII K θ t 1 = L184.qd2 θ (dataA K θ) (dataB K) t := fun t => by
    rw [Identity.qII1_eq]; simp [yII, v1, v2, L184.qd2, L184.yL2, div_eq_inv_mul]
  have eq : ∀ t, qII K θ t = qdPt θ (dataA K θ) (dataB K) t := fun t => by
    ext i; fin_cases i
    · simp [qdPt, e0]
    · simp [qdPt, f1]
  set V := Lem1751.tipV θ (dataA K θ) (dataB K)
  have hV1 : ⟪V, e1 θ 0⟫ = dataA K θ 0 := by
    rw [PartialQ.inner_e1', add_zero]
    simp only [V, Lem1751.tipV, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  have hV2 : ⟪V, e2 (π - θ)⟫ = dataB K (π - θ) := by
    rw [PartialQ.inner_e2', sin_pi_sub, cos_pi_sub]
    simp only [V, Lem1751.tipV, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  rw [lemma1754_gamma h0 h1 hK hFH hV1 hV2, Qsupp, eq, eq]
  simp only [e0, f1]
  rfl
