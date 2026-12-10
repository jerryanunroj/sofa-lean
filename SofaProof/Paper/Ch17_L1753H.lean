import SofaProof.Paper.Ch17_L1753X

/-!
# (17.14) for the signed area `Q(d) = J(Γ_d)` of (17.13) on all of `H`

Section 17.5.1, after (17.13): "`Q` is a polynomial of degree 2 on `H`. Its homogeneous quadratic
part `Q₂` is obtained by replacing `w` by `0`, so for `d₀ ∈ H` and `L ∈ H`
`Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)` (17.14)." Here `H = C²([0, γ])²`, `γ = π − θ`, with no
endpoint conditions.

## Conventions

* `Q = Lem1751.Qd`, the signed area (17.13) of
  `q (t : 0 → γ) → C(0) → C (t : 0 → γ) → V → A(0) → A (t : 0 → γ) → q(0)`, `q = y − w`.
* As for smooth caps (`Lem1751.IsSmoothCap`) and Lemma 17.5.2, the data are `C²` on all of `ℝ`
  (`ContDiff ℝ 2`); every object depends only on `a, b, a′, b′` on `[0, γ]`.
* `Q₂ = L1753.Q2` (Lemma 17.5.3, coordinates with one-sided derivatives on `[0, γ]`).
* `QdW θ w a b` is (17.13) with the offset `w` as a parameter: `Qd = QdW θ w_II` by definition
  (`Qd_eq_QdW`), and "replacing `w` by `0`" is `QdW θ 0`; `Q2_eq_QdW_zero` shows
  `L1753.Q2 = QdW θ 0`.
* The paper does not print `DQ(d₀)[L]`; here it is the explicit formula `DQd θ a₀ b₀ a b`, the
  polarization of (17.13) between `d₀` and `L` (three integrals and eight boundary cross
  products), proved linear in `L` and equal to the derivative of `s ↦ Q(d₀ + s L)` at `0`.

## Main results

* `eq1714_H`: **(17.14)**, `Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)` for all `C²` `d₀`, `L`, no
  endpoint conditions, `θ < π` (in particular `π/2 < θ < π`).
* `eq1714_W`: the same with `Q₂` written as `QdW θ 0` (no condition on `θ`).
* `Q2_eq_QdW_zero`: `Q₂` is `Q` with `w` replaced by `0`.
* `DQd_add`, `DQd_smul`: `L ↦ DQ(d₀)[L]` is linear. `Q2_smul`: `Q₂(s L) = s² Q₂(L)`.
* `Qd_line`, `Qd_smul`: `Q(d₀ + s L) = Q(d₀) + s DQ(d₀)[L] + s² Q₂(L)`, and
  `Q(s L) = Q(0) + s DQ(0)[L] + s² Q₂(L)`.
* `hasDerivAt_Qd`: `DQ(d₀)[L]` is the derivative at `s = 0` of `s ↦ Q(d₀ + s L)`.
* `DQd_eq_DQsupp`: on `H₁ × H₀`, `DQd` is the linear term `L1753X.DQsupp` of the Lipschitz
  extension (`L1753X.eq1714`).

## Proof

`q_{d₀ + L} = q_{d₀} + y_L`, `C_{d₀ + L} = C_{d₀} + C_L`, `A_{d₀ + L} = A_{d₀} + A_L` and
`V_{d₀ + L} = V_{d₀} + V_L` exactly, and for `C¹` plane curves
`J(x + z) = J(x) + ½ ∫ (x × z′ + z × x′) + J(z)` (`curveJ_add`); the boundary cross products are
bilinear.
-/

noncomputable section

namespace AngledSofa.Paper.L1753H

open Real Set MeasureTheory AngledSofa.Acute AngledSofa.Obtuse intervalIntegral Filter Topology

/-! ## Definitions -/

/-- The signed area (17.13) with the offset `w` of the inner corner `q = y − w` taken as a
parameter: `J(q) + J(C) + J(A) + ½ [q(γ) × C(0) + C(γ) × V + V × A(0) + A(γ) × q(0)]` with
`q = y − w`. For `w = w_II` this is `Lem1751.Qd` (`Qd_eq_QdW`, by definition); "replacing `w` by
`0`" is `QdW θ 0`. -/
def QdW (θ : ℝ) (w : ℝ → ℝ²) (a b : ℝ → ℝ) : ℝ :=
  curveJ (fun t => Tip.yH θ a b t - w t) 0 (π - θ) + curveJ (Tip.CH b) 0 (π - θ) +
    curveJ (Tip.AH θ a) 0 (π - θ) +
    (1 / 2) * (cross (Tip.yH θ a b (π - θ) - w (π - θ)) (Tip.CH b 0) +
      cross (Tip.CH b (π - θ)) (Lem1751.tipV θ a b) +
      cross (Lem1751.tipV θ a b) (Tip.AH θ a 0) +
      cross (Tip.AH θ a (π - θ)) (Tip.yH θ a b 0 - w 0))

/-- **`DQ(d₀)[L]`**, the linear term of (17.14) for the signed area `Q = Qd` of (17.13): the
polarization of (17.13) between `d₀ = (a₀, b₀)` (through `q_{d₀}`, `C_{d₀}`, `A_{d₀}`, `V_{d₀}`)
and `L = (a, b)` (through `y_L`, `C_L`, `A_L`, `V_L`):
`½ ∫₀^γ (q₀ × y_L′ + y_L × q₀′) + ½ ∫₀^γ (C₀ × C_L′ + C_L × C₀′) + ½ ∫₀^γ (A₀ × A_L′ + A_L × A₀′)`
`+ ½ [q₀(γ) × C_L(0) + y_L(γ) × C₀(0) + C₀(γ) × V_L + C_L(γ) × V₀ + V₀ × A_L(0) + V_L × A₀(0)`
`+ A₀(γ) × y_L(0) + A_L(γ) × q₀(0)]`. -/
def DQd (θ : ℝ) (a0 b0 a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..(π - θ),
      (cross (Lem1751.qH θ a0 b0 t) (deriv (Tip.yH θ a b) t) +
        cross (Tip.yH θ a b t) (deriv (Lem1751.qH θ a0 b0) t))) +
    (1 / 2) * (∫ t in (0 : ℝ)..(π - θ),
      (cross (Tip.CH b0 t) (deriv (Tip.CH b) t) + cross (Tip.CH b t) (deriv (Tip.CH b0) t))) +
    (1 / 2) * (∫ t in (0 : ℝ)..(π - θ),
      (cross (Tip.AH θ a0 t) (deriv (Tip.AH θ a) t) +
        cross (Tip.AH θ a t) (deriv (Tip.AH θ a0) t))) +
    (1 / 2) * (cross (Lem1751.qH θ a0 b0 (π - θ)) (Tip.CH b 0) +
      cross (Tip.yH θ a b (π - θ)) (Tip.CH b0 0) +
      cross (Tip.CH b0 (π - θ)) (Lem1751.tipV θ a b) +
      cross (Tip.CH b (π - θ)) (Lem1751.tipV θ a0 b0) +
      cross (Lem1751.tipV θ a0 b0) (Tip.AH θ a 0) +
      cross (Lem1751.tipV θ a b) (Tip.AH θ a0 0) +
      cross (Tip.AH θ a0 (π - θ)) (Tip.yH θ a b 0) +
      cross (Tip.AH θ a (π - θ)) (Lem1751.qH θ a0 b0 0))

/-- `Qd` is `QdW` at the offset `w_II` of Section 17.1. -/
theorem Qd_eq_QdW (θ : ℝ) (a b : ℝ → ℝ) : Lem1751.Qd θ a b = QdW θ (wII θ) a b := rfl

/-- `QdW` at `w = 0`: `q` replaced by `y`. -/
theorem QdW_zero (θ : ℝ) (a b : ℝ → ℝ) :
    QdW θ 0 a b = curveJ (Tip.yH θ a b) 0 (π - θ) + curveJ (Tip.CH b) 0 (π - θ) +
      curveJ (Tip.AH θ a) 0 (π - θ) +
      (1 / 2) * (cross (Tip.yH θ a b (π - θ)) (Tip.CH b 0) +
        cross (Tip.CH b (π - θ)) (Lem1751.tipV θ a b) +
        cross (Lem1751.tipV θ a b) (Tip.AH θ a 0) +
        cross (Tip.AH θ a (π - θ)) (Tip.yH θ a b 0)) := by
  simp only [QdW, Pi.zero_apply, sub_zero]

/-! ## Helpers -/

theorem cross_cont {x z : ℝ → ℝ²} (hx : Continuous x) (hz : Continuous z) :
    Continuous fun t => cross (x t) (z t) := by
  unfold cross; fun_prop

/-- `J(x + z) = J(x) + ½ ∫ (x × z′ + z × x′) + J(z)` for `C¹` plane curves. -/
theorem curveJ_add {x z : ℝ → ℝ²} (hx : ContDiff ℝ 1 x) (hz : ContDiff ℝ 1 z) (α β : ℝ) :
    curveJ (fun t => x t + z t) α β = curveJ x α β +
      (1 / 2) * (∫ t in α..β, (cross (x t) (deriv z t) + cross (z t) (deriv x t))) +
      curveJ z α β := by
  have hxc := hx.continuous
  have hzc := hz.continuous
  have hx' := hx.continuous_deriv le_rfl
  have hz' := hz.continuous_deriv le_rfl
  have e : ∀ t, cross (x t + z t) (deriv (fun t => x t + z t) t) = cross (x t) (deriv x t) +
      (cross (x t) (deriv z t) + cross (z t) (deriv x t)) + cross (z t) (deriv z t) := fun t => by
    rw [show deriv (fun t => x t + z t) t = deriv x t + deriv z t from
      (((hx.differentiable one_ne_zero) t).hasDerivAt.add
        ((hz.differentiable one_ne_zero) t).hasDerivAt).deriv]
    simp only [cross, PiLp.add_apply]; ring
  unfold curveJ
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · ring
  · exact (cross_cont hxc hx').intervalIntegrable _ _
  · exact ((cross_cont hxc hz').add (cross_cont hzc hx')).intervalIntegrable _ _
  · exact ((cross_cont hxc hx').add ((cross_cont hxc hz').add
      (cross_cont hzc hx'))).intervalIntegrable _ _
  · exact (cross_cont hzc hz').intervalIntegrable _ _

/-- The polarization integral `∫ (x × z′ + z × x′)` is additive in `z`. -/
theorem pol_add {x z z' : ℝ → ℝ²} (hx : ContDiff ℝ 1 x) (hz : ContDiff ℝ 1 z)
    (hz' : ContDiff ℝ 1 z') (α β : ℝ) :
    ∫ t in α..β, (cross (x t) (deriv (fun t => z t + z' t) t) + cross (z t + z' t) (deriv x t)) =
      (∫ t in α..β, (cross (x t) (deriv z t) + cross (z t) (deriv x t))) +
        ∫ t in α..β, (cross (x t) (deriv z' t) + cross (z' t) (deriv x t)) := by
  have hxc := hx.continuous
  have hzc := hz.continuous
  have hzc' := hz'.continuous
  have hx' := hx.continuous_deriv le_rfl
  have hd := hz.continuous_deriv le_rfl
  have hd' := hz'.continuous_deriv le_rfl
  have i1 : IntervalIntegrable (fun t => cross (x t) (deriv z t) + cross (z t) (deriv x t))
      volume α β := ((cross_cont hxc hd).add (cross_cont hzc hx')).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => cross (x t) (deriv z' t) + cross (z' t) (deriv x t))
      volume α β := ((cross_cont hxc hd').add (cross_cont hzc' hx')).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show deriv (fun t => z t + z' t) t = deriv z t + deriv z' t from
    (((hz.differentiable one_ne_zero) t).hasDerivAt.add
      ((hz'.differentiable one_ne_zero) t).hasDerivAt).deriv]
  simp only [cross, PiLp.add_apply]; ring

/-- The polarization integral is homogeneous in `z`. -/
theorem pol_smul (x z : ℝ → ℝ²) (s α β : ℝ) :
    ∫ t in α..β, (cross (x t) (deriv (fun t => s • z t) t) + cross (s • z t) (deriv x t)) =
      s * ∫ t in α..β, (cross (x t) (deriv z t) + cross (z t) (deriv x t)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show deriv (fun t => s • z t) t = s • deriv z t from deriv_const_smul_field s z]
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-! ## The curves of `d = (a, b)`: coordinates, regularity, linearity -/

section Curves

variable {θ : ℝ}

theorem yH_coord0 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : Tip.yH θ a b t 0 = L1753.y1 θ a b t := by
  simp only [Tip.yH, Tip.yv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Tip.v1_zero,
    Tip.v2_zero, L1753.y1, cos_add]
  ring

theorem yH_coord1 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : Tip.yH θ a b t 1 = L1753.y2 θ a b t := by
  simp only [Tip.yH, Tip.yv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Tip.v1_one,
    Tip.v2_one, L1753.y2, sin_add]
  ring

theorem contDiff_yH {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 1 (Tip.yH θ a b) := by
  have h1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  rw [contDiff_piLp]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, yH_coord0]; unfold L1753.y1; fun_prop
  · simp only [Fin.mk_one, yH_coord1]; unfold L1753.y2; fun_prop

theorem contDiff_qH {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 1 (Lem1751.qH θ a b) := by
  have h1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  rw [contDiff_piLp]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, P1761c.qH_coord0]
    unfold AngledSofa.Paper.L184.qd1 AngledSofa.Paper.L184.yL1; fun_prop
  · simp only [Fin.mk_one, P1761c.qH_coord1]
    unfold AngledSofa.Paper.L184.qd2 AngledSofa.Paper.L184.yL2; fun_prop

theorem contDiff_CH {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) : ContDiff ℝ 1 (Tip.CH b) := by
  have h1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv b) := hb.deriv'
  rw [contDiff_piLp]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, P1761c.CH_coord0]; unfold AngledSofa.Paper.L184.arcC1; fun_prop
  · simp only [Fin.mk_one, P1761c.CH_coord1]; unfold AngledSofa.Paper.L184.arcC2; fun_prop

theorem contDiff_AH {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (Tip.AH θ a) := by
  have h1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv a) := ha.deriv'
  rw [contDiff_piLp]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, P1761c.AH_coord0]; unfold AngledSofa.Paper.L184.arcA1; fun_prop
  · simp only [Fin.mk_one, P1761c.AH_coord1]; unfold AngledSofa.Paper.L184.arcA2; fun_prop

theorem yH_add (θ : ℝ) (a b a' b' : ℝ → ℝ) :
    Tip.yH θ (a + a') (b + b') = fun t => Tip.yH θ a b t + Tip.yH θ a' b' t := by
  funext t; simp only [Tip.yH, Tip.yv, Pi.add_apply]; module

theorem yH_smul (θ s : ℝ) (a b : ℝ → ℝ) :
    Tip.yH θ (s • a) (s • b) = fun t => s • Tip.yH θ a b t := by
  funext t; simp only [Tip.yH, Tip.yv, Pi.smul_apply, smul_eq_mul]; module

/-- `q_{d₀ + L} = q_{d₀} + y_L`: the offset `w` does not depend on the data. -/
theorem qH_add (θ : ℝ) (a0 b0 a b : ℝ → ℝ) :
    Lem1751.qH θ (a0 + a) (b0 + b) = fun t => Lem1751.qH θ a0 b0 t + Tip.yH θ a b t := by
  funext t; simp only [Lem1751.qH, Tip.yH, Tip.yv, Pi.add_apply]; module

theorem CH_add {b b' : ℝ → ℝ} (hb : Differentiable ℝ b) (hb' : Differentiable ℝ b') :
    Tip.CH (b + b') = fun t => Tip.CH b t + Tip.CH b' t := by
  funext t
  simp only [Tip.CH, Tip.Cv, Pi.add_apply, deriv_add (hb t) (hb' t)]
  module

theorem CH_smul (s : ℝ) (b : ℝ → ℝ) : Tip.CH (s • b) = fun t => s • Tip.CH b t := by
  funext t
  simp only [Tip.CH, Tip.Cv, Pi.smul_apply, deriv_const_smul_field, smul_eq_mul]
  module

theorem AH_add {a a' : ℝ → ℝ} (ha : Differentiable ℝ a) (ha' : Differentiable ℝ a') :
    Tip.AH θ (a + a') = fun t => Tip.AH θ a t + Tip.AH θ a' t := by
  funext t
  simp only [Tip.AH, Tip.Av, Pi.add_apply, deriv_add (ha t) (ha' t)]
  module

theorem AH_smul (s : ℝ) (a : ℝ → ℝ) : Tip.AH θ (s • a) = fun t => s • Tip.AH θ a t := by
  funext t
  simp only [Tip.AH, Tip.Av, Pi.smul_apply, deriv_const_smul_field, smul_eq_mul]
  module

theorem tipV_add (θ : ℝ) (a0 b0 a b : ℝ → ℝ) :
    Lem1751.tipV θ (a0 + a) (b0 + b) = Lem1751.tipV θ a0 b0 + Lem1751.tipV θ a b := by
  ext i; fin_cases i <;>
    simp [Lem1751.tipV] <;> ring

theorem tipV_smul (θ s : ℝ) (a b : ℝ → ℝ) :
    Lem1751.tipV θ (s • a) (s • b) = s • Lem1751.tipV θ a b := by
  ext i; fin_cases i <;>
    simp [Lem1751.tipV] <;> ring

end Curves


/-! ## (17.14) -/

section Expansion

variable {θ : ℝ} {a0 b0 a b : ℝ → ℝ}

/-- **(17.14) with `Q₂` in the form "`w` replaced by `0`"**: for `C²` data `d₀ = (a₀, b₀)` and
`L = (a, b)`, with no endpoint conditions and no condition on `θ`,
`Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q_{w=0}(L)`. -/
theorem eq1714_W (θ : ℝ) (ha0 : ContDiff ℝ 2 a0) (hb0 : ContDiff ℝ 2 b0) (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) :
    Lem1751.Qd θ (a0 + a) (b0 + b) = Lem1751.Qd θ a0 b0 + DQd θ a0 b0 a b + QdW θ 0 a b := by
  have da0 : Differentiable ℝ a0 := ha0.differentiable (by norm_num)
  have db0 : Differentiable ℝ b0 := hb0.differentiable (by norm_num)
  have da : Differentiable ℝ a := ha.differentiable (by norm_num)
  have db : Differentiable ℝ b := hb.differentiable (by norm_num)
  rw [QdW_zero]
  unfold Lem1751.Qd
  rw [qH_add, CH_add db0 db, AH_add da0 da, tipV_add,
    curveJ_add (contDiff_qH ha0 hb0) (contDiff_yH ha hb),
    curveJ_add (contDiff_CH hb0) (contDiff_CH hb), curveJ_add (contDiff_AH ha0) (contDiff_AH ha)]
  simp only [DQd, cross, PiLp.add_apply]
  ring

/-! ### `Q₂ = Q` with `w` replaced by `0` -/

theorem d1_eq (hγ : 0 < π - θ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : L1753.d1 θ f t = deriv f t :=
  (hf t).derivWithin (uniqueDiffOn_Icc hγ t ht)

theorem J_congr {γ : ℝ} (hγ : 0 < γ) {p1 p2 q1 q2 : ℝ → ℝ} (h1 : EqOn p1 q1 (Icc 0 γ))
    (h2 : EqOn p2 q2 (Icc 0 γ)) : L1753.J γ p1 p2 = L1753.J γ q1 q2 := by
  unfold L1753.J
  congr 1
  refine L1753.integral_congr_Ioo hγ.le fun t ht => ?_
  have hn : Icc 0 γ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [h1 (Ioo_subset_Icc_self ht), h2 (Ioo_subset_Icc_self ht),
    (Filter.eventuallyEq_of_mem hn h1).deriv_eq, (Filter.eventuallyEq_of_mem hn h2).deriv_eq]

/-- **`Q₂` is `Q` with `w` replaced by `0`**: for `C²` data and `θ < π`, the quadratic part
`L1753.Q2` (written in coordinates with one-sided derivatives on `[0, γ]`) is the signed area
(17.13) with `q = y − w` replaced by `y`. -/
theorem Q2_eq_QdW_zero (h1 : θ < π) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    L1753.Q2 θ a b = QdW θ 0 a b := by
  have hγ : 0 < π - θ := by linarith
  have da : Differentiable ℝ a := ha.differentiable (by norm_num)
  have db : Differentiable ℝ b := hb.differentiable (by norm_num)
  have m0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ.le⟩
  have mγ : π - θ ∈ Icc 0 (π - θ) := ⟨hγ.le, le_rfl⟩
  have eC1 : EqOn (L1753.C1 θ b) (AngledSofa.Paper.L184.arcC1 b) (Icc 0 (π - θ)) := fun t ht => by
    simp only [L1753.C1, AngledSofa.Paper.L184.arcC1, d1_eq hγ db ht]
  have eC2 : EqOn (L1753.C2 θ b) (AngledSofa.Paper.L184.arcC2 b) (Icc 0 (π - θ)) := fun t ht => by
    simp only [L1753.C2, AngledSofa.Paper.L184.arcC2, d1_eq hγ db ht]
  have eA1 : EqOn (L1753.A1 θ a) (AngledSofa.Paper.L184.arcA1 θ a) (Icc 0 (π - θ)) :=
    fun t ht => by simp only [L1753.A1, AngledSofa.Paper.L184.arcA1, d1_eq hγ da ht]
  have eA2 : EqOn (L1753.A2 θ a) (AngledSofa.Paper.L184.arcA2 θ a) (Icc 0 (π - θ)) :=
    fun t ht => by simp only [L1753.A2, AngledSofa.Paper.L184.arcA2, d1_eq hγ da ht]
  have hV0 : Lem1751.tipV θ a b 0 = L1753.V1 θ a b := by simp [Lem1751.tipV, L1753.V1]
  have hV1 : Lem1751.tipV θ a b 1 = L1753.V2 θ a b := by simp [Lem1751.tipV, L1753.V2]
  rw [QdW_zero,
    P1761c.curveJ_coord ((contDiff_yH ha hb).differentiable one_ne_zero) (yH_coord0 θ a b)
      (yH_coord1 θ a b),
    P1761c.curveJ_coord ((contDiff_CH hb).differentiable one_ne_zero) (P1761c.CH_coord0 b)
      (P1761c.CH_coord1 b),
    P1761c.curveJ_coord ((contDiff_AH (θ := θ) ha).differentiable one_ne_zero)
      (P1761c.AH_coord0 θ a) (P1761c.AH_coord1 θ a),
    L1753.Q2, J_congr hγ eC1 eC2, J_congr hγ eA1 eA2, eC1 m0, eC2 m0, eC1 mγ, eC2 mγ, eA1 m0,
    eA2 m0, eA1 mγ, eA2 mγ]
  simp only [L1753.J, cross, L1753.crs, yH_coord0, yH_coord1, P1761c.CH_coord0, P1761c.CH_coord1,
    P1761c.AH_coord0, P1761c.AH_coord1, hV0, hV1]

/-- **(17.14)**, as printed: for `θ < π` (in particular on `π/2 < θ < π`) and `C²` data
`d₀ = (a₀, b₀)`, `L = (a, b)` with no endpoint conditions,
`Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)`, with `Q = Lem1751.Qd` the signed area (17.13),
`DQ(d₀)[L] = DQd θ a₀ b₀ a b`, and `Q₂ = L1753.Q2`. -/
theorem eq1714_H (h1 : θ < π) (ha0 : ContDiff ℝ 2 a0) (hb0 : ContDiff ℝ 2 b0)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    Lem1751.Qd θ (a0 + a) (b0 + b) = Lem1751.Qd θ a0 b0 + DQd θ a0 b0 a b + L1753.Q2 θ a b := by
  rw [eq1714_W θ ha0 hb0 ha hb, Q2_eq_QdW_zero h1 ha hb]

/-! ### `DQ(d₀)` is linear, `Q₂` is homogeneous of degree 2 -/

/-- `DQ(d₀)[s L] = s DQ(d₀)[L]` (no regularity needed). -/
theorem DQd_smul (θ s : ℝ) (a0 b0 a b : ℝ → ℝ) :
    DQd θ a0 b0 (s • a) (s • b) = s * DQd θ a0 b0 a b := by
  rw [DQd, DQd, yH_smul, CH_smul, AH_smul, tipV_smul]
  beta_reduce
  rw [pol_smul, pol_smul, pol_smul]
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `DQ(d₀)[L + L'] = DQ(d₀)[L] + DQ(d₀)[L']` for `C²` data. -/
theorem DQd_add {a' b' : ℝ → ℝ} (ha0 : ContDiff ℝ 2 a0) (hb0 : ContDiff ℝ 2 b0)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (ha' : ContDiff ℝ 2 a') (hb' : ContDiff ℝ 2 b') :
    DQd θ a0 b0 (a + a') (b + b') = DQd θ a0 b0 a b + DQd θ a0 b0 a' b' := by
  have da : Differentiable ℝ a := ha.differentiable (by norm_num)
  have db : Differentiable ℝ b := hb.differentiable (by norm_num)
  have da' : Differentiable ℝ a' := ha'.differentiable (by norm_num)
  have db' : Differentiable ℝ b' := hb'.differentiable (by norm_num)
  rw [DQd, DQd, DQd, yH_add, CH_add db db', AH_add da da', tipV_add]
  beta_reduce
  rw [pol_add (contDiff_qH ha0 hb0) (contDiff_yH ha hb) (contDiff_yH ha' hb'),
    pol_add (contDiff_CH hb0) (contDiff_CH hb) (contDiff_CH hb'),
    pol_add (contDiff_AH ha0) (contDiff_AH ha) (contDiff_AH ha')]
  simp only [cross, PiLp.add_apply]
  ring

theorem d1_smul (θ s : ℝ) (f : ℝ → ℝ) : L1753.d1 θ (s • f) = fun t => s * L1753.d1 θ f t := by
  funext t
  exact derivWithin_const_mul_field (v := f) s

theorem J_smul (γ s : ℝ) (p1 p2 : ℝ → ℝ) :
    L1753.J γ (fun t => s * p1 t) (fun t => s * p2 t) = s ^ 2 * L1753.J γ p1 p2 := by
  have e : ∀ t, s * p1 t * (s * deriv p2 t) - s * p2 t * (s * deriv p1 t) =
      s ^ 2 * (p1 t * deriv p2 t - p2 t * deriv p1 t) := fun t => by ring
  unfold L1753.J
  simp only [deriv_const_mul_field', e, intervalIntegral.integral_const_mul]
  ring

/-- `Q₂(s L) = s² Q₂(L)` (no regularity needed). -/
theorem Q2_smul (θ s : ℝ) (a b : ℝ → ℝ) :
    L1753.Q2 θ (s • a) (s • b) = s ^ 2 * L1753.Q2 θ a b := by
  have ey1 : L1753.y1 θ (s • a) (s • b) = fun t => s * L1753.y1 θ a b t := by
    funext t; simp only [L1753.y1, Pi.smul_apply, smul_eq_mul]; ring
  have ey2 : L1753.y2 θ (s • a) (s • b) = fun t => s * L1753.y2 θ a b t := by
    funext t; simp only [L1753.y2, Pi.smul_apply, smul_eq_mul]; ring
  have eC1 : L1753.C1 θ (s • b) = fun t => s * L1753.C1 θ b t := by
    funext t; simp only [L1753.C1, d1_smul, Pi.smul_apply, smul_eq_mul]; ring
  have eC2 : L1753.C2 θ (s • b) = fun t => s * L1753.C2 θ b t := by
    funext t; simp only [L1753.C2, d1_smul, Pi.smul_apply, smul_eq_mul]; ring
  have eA1 : L1753.A1 θ (s • a) = fun t => s * L1753.A1 θ a t := by
    funext t; simp only [L1753.A1, d1_smul, Pi.smul_apply, smul_eq_mul]; ring
  have eA2 : L1753.A2 θ (s • a) = fun t => s * L1753.A2 θ a t := by
    funext t; simp only [L1753.A2, d1_smul, Pi.smul_apply, smul_eq_mul]; ring
  have eV1 : L1753.V1 θ (s • a) (s • b) = s * L1753.V1 θ a b := by
    simp only [L1753.V1, Pi.smul_apply, smul_eq_mul]; ring
  have eV2 : L1753.V2 θ (s • a) (s • b) = s * L1753.V2 θ a b := by
    simp only [L1753.V2, Pi.smul_apply, smul_eq_mul]; ring
  rw [L1753.Q2, L1753.Q2, ey1, ey2, eC1, eC2, eA1, eA2, eV1, eV2, J_smul, J_smul, J_smul]
  simp only [L1753.crs]
  ring

/-! ### `DQ(d₀)[L]` is the derivative of `Q` at `d₀` in the direction `L` -/

/-- Along the line `d₀ + s L`: `Q(d₀ + s L) = Q(d₀) + s DQ(d₀)[L] + s² Q₂(L)`, so `Q` is a
polynomial of degree 2 on each line of `H`. -/
theorem Qd_line (h1 : θ < π) (ha0 : ContDiff ℝ 2 a0) (hb0 : ContDiff ℝ 2 b0)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (s : ℝ) :
    Lem1751.Qd θ (a0 + s • a) (b0 + s • b) =
      Lem1751.Qd θ a0 b0 + s * DQd θ a0 b0 a b + s ^ 2 * L1753.Q2 θ a b := by
  have hsa : ContDiff ℝ 2 (s • a) := ha.const_smul s
  have hsb : ContDiff ℝ 2 (s • b) := hb.const_smul s
  rw [eq1714_H h1 ha0 hb0 hsa hsb, DQd_smul, Q2_smul]

/-- The homogeneous quadratic part along rays from `0`:
`Q(s L) = Q(0) + s DQ(0)[L] + s² Q₂(L)`. -/
theorem Qd_smul (h1 : θ < π) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (s : ℝ) :
    Lem1751.Qd θ (s • a) (s • b) =
      Lem1751.Qd θ 0 0 + s * DQd θ 0 0 a b + s ^ 2 * L1753.Q2 θ a b := by
  have h0 : ContDiff ℝ 2 (0 : ℝ → ℝ) := contDiff_zero_fun
  have h := Qd_line h1 h0 h0 ha hb s
  rwa [zero_add, zero_add] at h

/-- **`DQ(d₀)[L]` is the derivative** at `s = 0` of `s ↦ Q(d₀ + s L)`. -/
theorem hasDerivAt_Qd (h1 : θ < π) (ha0 : ContDiff ℝ 2 a0) (hb0 : ContDiff ℝ 2 b0)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    HasDerivAt (fun s : ℝ => Lem1751.Qd θ (a0 + s • a) (b0 + s • b)) (DQd θ a0 b0 a b) 0 := by
  have hf : (fun s : ℝ => Lem1751.Qd θ (a0 + s • a) (b0 + s • b)) =
      fun s => Lem1751.Qd θ a0 b0 + (s * DQd θ a0 b0 a b + s ^ 2 * L1753.Q2 θ a b) :=
    funext fun s => by rw [Qd_line h1 ha0 hb0 ha hb s, add_assoc]
  rw [hf]
  have := (((hasDerivAt_id' (0 : ℝ)).mul_const (DQd θ a0 b0 a b)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (L1753.Q2 θ a b))).const_add (Lem1751.Qd θ a0 b0)
  simpa using this

/-- On `H₁ × H₀` (`a₀(γ) = b₀(0) = ½`, `a(γ) = b(0) = 0`), `DQd` agrees with the linear term
`L1753X.DQsupp` of the Lipschitz extension. -/
theorem DQd_eq_DQsupp (h0 : π / 2 < θ) (h1 : θ < π) (ha0 : ContDiff ℝ 2 a0)
    (hb0 : ContDiff ℝ 2 b0) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (ha0γ : a0 (π - θ) = 1 / 2) (hb00 : b0 0 = 1 / 2) (haγ : a (π - θ) = 0) (hb0' : b 0 = 0) :
    DQd θ a0 b0 a b = L1753X.DQsupp θ a0 b0 a b := by
  have e1 := L1753X.eq1714_C2 h0 h1 ha0 hb0 ha hb ha0γ hb00 haγ hb0'
  have e2 : Lem1751.Qd θ (fun t => a0 t + a t) (fun t => b0 t + b t) =
      Lem1751.Qd θ a0 b0 + DQd θ a0 b0 a b + L1753.Q2 θ a b := eq1714_H h1 ha0 hb0 ha hb
  linarith

end Expansion

end AngledSofa.Paper.L1753H
