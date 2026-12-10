import SofaProof.Paper.Ch17_L1753L
import SofaProof.Paper.Ch17_L1754W

/-!
# (17.14): the expansion `Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)` on Lipschitz data

Section 17.5.1, after (17.13): "`Q` is a polynomial of degree 2 on `H`. Its homogeneous quadratic
part `Q₂` is obtained by replacing `w` by `0`, so for `d₀ ∈ H` and `L ∈ H`
`Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)` (17.14)."

## Conventions

As in `Ch17_L1753L.lean` and `Ch17_L1754W.lean`, `W^{1,2}` data are Lipschitz (`LipI` on
`[0, γ]`, `γ = π − θ`), and `Q` on such data is the expression of Lemma 17.5.4,
`Qsupp θ a b = J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))` (`L1754.Qsupp`), which equals the
signed area (17.13) on `C²` data with `a(γ) = b(0) = ½` (`L1754.Qd_eq_Qsupp`). Its quadratic part
(replace `w` by `0`, i.e. `q` by `y`) is `Q2supp` (`L1753L.Q2supp`, Lemma 17.5.3). The paper does
not print `DQ(d₀)[L]`; here it is the explicit linear term `DQsupp θ a₀ b₀ a b` (with `q_{d₀}`,
`V_{d₀}` of `d₀` and `y_L`, `V_L` of `L`):
`½ ∫₀^γ (q_{d₀} × y_L′ + y_L × q_{d₀}′) + ∫₀^γ (b₀ b − b₀′ b′) + ∫₀^γ (a₀ a − a₀′ a′) + bndD`,
and it is shown to be the derivative of `Q` at `d₀` in the direction `L`.

As printed, `d₀` and `L` range over all data: no endpoint conditions are imposed.

## Main results (`π/2 < θ < π`; all data Lipschitz on `[0, γ]`)

* `eq1714`: **(17.14)**, `Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)` for all `d₀`, `L`.
* `Q2supp_smul`: `Q₂(s L) = s² Q₂(L)` (homogeneous quadratic).
* `DQsupp_smul`, `DQsupp_add`: `L ↦ DQ(d₀)[L]` is linear.
* `Qsupp_line`, `hasDerivAt_Qsupp`: `Q(d₀ + s L) = Q(d₀) + s DQ(d₀)[L] + s² Q₂(L)`, so
  `DQ(d₀)[L]` is the derivative at `s = 0` of `s ↦ Q(d₀ + s L)`.
* `eq1714_C2`: the same expansion for the signed area `Qd` of (17.13) itself, on `C²` data with
  `d₀ ∈ H₁`, `L ∈ H₀` (where `Q₂ = L1753.Q2`).
* `DQsupp_teardrop`: Proposition 17.6.1(c) with this `DQ`: `DQ(d_T)[L] = 0` for `L ∈ H₀`.

## Proof

`q_{d₀ + L} = q_{d₀} + y_L` and `V_{d₀ + L} = V_{d₀} + V_L` exactly (`qd1_add`, `qd2_add`).
Almost everywhere `(f₀ + f)′ = f₀′ + f′` for Lipschitz `f₀`, `f` (`ae_deriv_add`), so the three
integrals of `Qsupp_decomp` split bilinearly (`cross_add`, `Tq_add`), and the boundary terms are a
polynomial identity in the traces.
-/

noncomputable section

namespace AngledSofa.Paper.L1753X

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Obtuse AngledSofa.Obtuse.Concavity
open AngledSofa.Paper.L1754 AngledSofa.Paper.L1754W AngledSofa.Paper.L1753L
open scoped RealInnerProductSpace

/-! ## Helpers -/

/-- Almost everywhere on `(0, γ)`, the derivative of a sum of Lipschitz functions is the sum of
the derivatives. -/
theorem ae_deriv_add {γ : ℝ} (hγ : 0 ≤ γ) {f g : ℝ → ℝ} (hf : LipI γ f) (hg : LipI γ g) :
    ∀ᵐ t, t ∈ Ioo 0 γ → deriv (fun t => f t + g t) t = deriv f t + deriv g t := by
  filter_upwards [hf.ae_diff hγ, hg.ae_diff hγ] with t h1 h2 ht
  exact deriv_add (h1 ht) (h2 ht)

/-- `∫ (f₀ + f)² − ((f₀ + f)′)² = ∫ (f₀² − f₀′²) + 2 ∫ (f₀ f − f₀′ f′) + ∫ (f² − f′²)`. -/
theorem Tq_add {θ : ℝ} (hγ : 0 ≤ π - θ) {f0 f : ℝ → ℝ} (l0 : LipI (π - θ) f0)
    (l : LipI (π - θ) f) :
    Tq θ (fun t => f0 t + f t) = Tq θ f0 +
      2 * (∫ t in (0 : ℝ)..(π - θ), (f0 t * f t - deriv f0 t * deriv f t)) + Tq θ f := by
  have i0 : IntervalIntegrable (fun t => f0 t ^ 2 - deriv f0 t ^ 2) volume 0 (π - θ) :=
    (((BM.of_lip l0).pow 2).sub ((BM.deriv l0).pow 2)).ii hγ
  have i1 : IntervalIntegrable (fun t => 2 * (f0 t * f t - deriv f0 t * deriv f t)) volume 0
      (π - θ) :=
    ((BM.of_lip l0).mul (BM.of_lip l) |>.sub ((BM.deriv l0).mul (BM.deriv l)) |>.const_mul 2).ii
      hγ
  have i2 : IntervalIntegrable (fun t => f t ^ 2 - deriv f t ^ 2) volume 0 (π - θ) :=
    (((BM.of_lip l).pow 2).sub ((BM.deriv l).pow 2)).ii hγ
  rw [Tq, Tq, Tq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i0 i1,
    ← intervalIntegral.integral_add (i0.add i1) i2]
  refine integral_congr_ioo hγ ?_
  filter_upwards [ae_deriv_add hγ l0 l] with t ht ht'
  rw [ht ht']
  ring

/-- The bilinear expansion of `∫ p × p′` for `p = p⁰ + r` with Lipschitz components. -/
theorem cross_add {γ : ℝ} (hγ : 0 ≤ γ) {p1 p2 r1 r2 : ℝ → ℝ} (lp1 : LipI γ p1)
    (lp2 : LipI γ p2) (lr1 : LipI γ r1) (lr2 : LipI γ r2) :
    ∫ t in (0 : ℝ)..γ, ((p1 t + r1 t) * deriv (fun t => p2 t + r2 t) t -
        (p2 t + r2 t) * deriv (fun t => p1 t + r1 t) t) =
      (∫ t in (0 : ℝ)..γ, (p1 t * deriv p2 t - p2 t * deriv p1 t)) +
      (∫ t in (0 : ℝ)..γ, (p1 t * deriv r2 t + r1 t * deriv p2 t - p2 t * deriv r1 t -
        r2 t * deriv p1 t)) +
      ∫ t in (0 : ℝ)..γ, (r1 t * deriv r2 t - r2 t * deriv r1 t) := by
  have i0 : IntervalIntegrable (fun t => p1 t * deriv p2 t - p2 t * deriv p1 t) volume 0 γ :=
    (((BM.of_lip lp1).mul (BM.deriv lp2)).sub ((BM.of_lip lp2).mul (BM.deriv lp1))).ii hγ
  have i1 : IntervalIntegrable (fun t => p1 t * deriv r2 t + r1 t * deriv p2 t -
      p2 t * deriv r1 t - r2 t * deriv p1 t) volume 0 γ :=
    (((((BM.of_lip lp1).mul (BM.deriv lr2)).add ((BM.of_lip lr1).mul (BM.deriv lp2))).sub
      ((BM.of_lip lp2).mul (BM.deriv lr1))).sub ((BM.of_lip lr2).mul (BM.deriv lp1))).ii hγ
  have i2 : IntervalIntegrable (fun t => r1 t * deriv r2 t - r2 t * deriv r1 t) volume 0 γ :=
    (((BM.of_lip lr1).mul (BM.deriv lr2)).sub ((BM.of_lip lr2).mul (BM.deriv lr1))).ii hγ
  rw [← intervalIntegral.integral_add i0 i1, ← intervalIntegral.integral_add (i0.add i1) i2]
  refine integral_congr_ioo hγ ?_
  filter_upwards [ae_deriv_add hγ lp1 lr1, ae_deriv_add hγ lp2 lr2] with t h1 h2 ht
  rw [h1 ht, h2 ht]
  ring

/-! ## The linear term `DQ(d₀)[L]` -/

/-- The boundary part of `DQ(d₀)[L]`: the terms of the boundary expression of `Q` that are linear
in `L` (one factor from `d₀ = (a₀, b₀)`, the other from `L = (a, b)`; `q` and `V` of `d₀`,
`y` and `V` of `L`). -/
def bndD (θ : ℝ) (a0 b0 a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (b (π - θ) * ⟪Lem1751.tipV θ a0 b0, v2 (π - θ)⟫ +
      b0 (π - θ) * ⟪Lem1751.tipV θ a b, v2 (π - θ)⟫ -
      b 0 * ⟪qdPt θ a0 b0 (π - θ), v2 0⟫ - b0 0 * ⟪yPt θ a b (π - θ), v2 0⟫) +
    (1 / 2) * (a (π - θ) * ⟪qdPt θ a0 b0 0, v1 θ (π - θ)⟫ +
      a0 (π - θ) * ⟪yPt θ a b 0, v1 θ (π - θ)⟫ -
      a 0 * ⟪Lem1751.tipV θ a0 b0, v1 θ 0⟫ - a0 0 * ⟪Lem1751.tipV θ a b, v1 θ 0⟫)

/-- **`DQ(d₀)[L]`**, the linear term of (17.14) on Lipschitz data: the part of
`Q(d₀ + L) = J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))` that is linear in `L`, where for
`d₀ + L` the corner is `q_{d₀} + y_L` and the tip is `V_{d₀} + V_L`:
`½ ∫₀^γ (q_{d₀} × y_L′ + y_L × q_{d₀}′) + ∫₀^γ (b₀ b − b₀′ b′) + ∫₀^γ (a₀ a − a₀′ a′)` plus the
boundary terms `bndD`. -/
def DQsupp (θ : ℝ) (a0 b0 a b : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..(π - θ),
      (L184.qd1 θ a0 b0 t * deriv (L1753.y2 θ a b) t +
        L1753.y1 θ a b t * deriv (L184.qd2 θ a0 b0) t -
        L184.qd2 θ a0 b0 t * deriv (L1753.y1 θ a b) t -
        L1753.y2 θ a b t * deriv (L184.qd1 θ a0 b0) t)) +
    (∫ t in (0 : ℝ)..(π - θ), (b0 t * b t - deriv b0 t * deriv b t)) +
    (∫ t in (0 : ℝ)..(π - θ), (a0 t * a t - deriv a0 t * deriv a t)) +
    bndD θ a0 b0 a b

/-- `Q₂` in the form of `Qsupp_decomp`. -/
theorem Q2supp_decomp (θ : ℝ) (a b : ℝ → ℝ) :
    Q2supp θ a b = (1 / 2) * (∫ t in (0 : ℝ)..(π - θ),
        (L1753.y1 θ a b t * deriv (L1753.y2 θ a b) t -
          L1753.y2 θ a b t * deriv (L1753.y1 θ a b) t)) +
      (1 / 2) * Tq θ b + (1 / 2) * Tq θ a +
      ((1 / 2) * (b (π - θ) * ⟪Lem1751.tipV θ a b, v2 (π - θ)⟫ - b 0 * ⟪yPt θ a b (π - θ), v2 0⟫) +
        (1 / 2) * (a (π - θ) * ⟪yPt θ a b 0, v1 θ (π - θ)⟫ -
          a 0 * ⟪Lem1751.tipV θ a b, v1 θ 0⟫)) := by
  rw [Q2supp, L1753.J, Ie2_eq, Ie1_eq, Tq, Tq]
  ring

theorem lipI_y1 {L θ : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) :
    LipI L (L1753.y1 θ a b) := P1851e.lipI_yL1 la lb

theorem lipI_y2 {L θ : ℝ} {a b : ℝ → ℝ} (la : LipI L a) (lb : LipI L b) :
    LipI L (L1753.y2 θ a b) := P1851e.lipI_yL2 la lb

theorem qd1_add (θ : ℝ) (a0 b0 a b : ℝ → ℝ) :
    L184.qd1 θ (fun t => a0 t + a t) (fun t => b0 t + b t) =
      fun t => L184.qd1 θ a0 b0 t + L1753.y1 θ a b t := by
  funext t; simp only [L184.qd1, L184.yL1, L1753.y1]; ring

theorem qd2_add (θ : ℝ) (a0 b0 a b : ℝ → ℝ) :
    L184.qd2 θ (fun t => a0 t + a t) (fun t => b0 t + b t) =
      fun t => L184.qd2 θ a0 b0 t + L1753.y2 θ a b t := by
  funext t; simp only [L184.qd2, L184.yL2, L1753.y2]; ring

/-- **(17.14) on Lipschitz data**: `Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)`. -/
theorem eq1714 {θ : ℝ} (_h0 : π / 2 < θ) (h1 : θ < π) {a0 b0 a b : ℝ → ℝ}
    (la0 : LipI (π - θ) a0) (lb0 : LipI (π - θ) b0) (la : LipI (π - θ) a) (lb : LipI (π - θ) b) :
    Qsupp θ (fun t => a0 t + a t) (fun t => b0 t + b t) =
      Qsupp θ a0 b0 + DQsupp θ a0 b0 a b + Q2supp θ a b := by
  have hγ : 0 ≤ π - θ := by linarith
  rw [Qsupp_decomp, Qsupp_decomp, Q2supp_decomp, DQsupp, TJ, TJ, qd1_add, qd2_add,
    cross_add hγ (P1851e.lipI_qd1 la0 lb0) (P1851e.lipI_qd2 la0 lb0) (lipI_y1 la lb)
      (lipI_y2 la lb), Tq_add hγ la0 la, Tq_add hγ lb0 lb]
  have hb : bnd θ (a0 0 + a 0) (a0 (π - θ) + a (π - θ)) (b0 0 + b 0) (b0 (π - θ) + b (π - θ)) =
      bnd θ (a0 0) (a0 (π - θ)) (b0 0) (b0 (π - θ)) + bndD θ a0 b0 a b +
      ((1 / 2) * (b (π - θ) * ⟪Lem1751.tipV θ a b, v2 (π - θ)⟫ - b 0 * ⟪yPt θ a b (π - θ), v2 0⟫) +
        (1 / 2) * (a (π - θ) * ⟪yPt θ a b 0, v1 θ (π - θ)⟫ -
          a 0 * ⟪Lem1751.tipV θ a b, v1 θ 0⟫)) := by
    simp only [bnd, bndD, tpt, qpt, qdPt, yPt, Lem1751.tipV, L184.qd1, L184.qd2, L184.yL1, L184.yL2,
      L1753.y1, L1753.y2, inner_v2', inner_v1', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hb]
  ring

/-! ## `Q₂` is homogeneous quadratic and `DQ(d₀)` is linear -/

theorem y1_smul (θ s : ℝ) (a b : ℝ → ℝ) :
    L1753.y1 θ (fun t => s * a t) (fun t => s * b t) = fun t => s * L1753.y1 θ a b t := by
  funext t; simp only [L1753.y1]; ring

theorem y2_smul (θ s : ℝ) (a b : ℝ → ℝ) :
    L1753.y2 θ (fun t => s * a t) (fun t => s * b t) = fun t => s * L1753.y2 θ a b t := by
  funext t; simp only [L1753.y2]; ring

/-- `Q₂(s L) = s² Q₂(L)`. -/
theorem Q2supp_smul (θ s : ℝ) (a b : ℝ → ℝ) :
    Q2supp θ (fun t => s * a t) (fun t => s * b t) = s ^ 2 * Q2supp θ a b := by
  rw [Q2supp_decomp, Q2supp_decomp, y1_smul, y2_smul, Tq, Tq, Tq, Tq, deriv_const_mul_field',
    deriv_const_mul_field', deriv_const_mul_field', deriv_const_mul_field']
  have i1 : ∫ t in (0 : ℝ)..(π - θ), (s * L1753.y1 θ a b t * (s * deriv (L1753.y2 θ a b) t) -
      s * L1753.y2 θ a b t * (s * deriv (L1753.y1 θ a b) t)) =
      s ^ 2 * ∫ t in (0 : ℝ)..(π - θ), (L1753.y1 θ a b t * deriv (L1753.y2 θ a b) t -
        L1753.y2 θ a b t * deriv (L1753.y1 θ a b) t) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  have i2 : ∀ f : ℝ → ℝ, ∫ t in (0 : ℝ)..(π - θ), ((s * f t) ^ 2 - (s * deriv f t) ^ 2) =
      s ^ 2 * ∫ t in (0 : ℝ)..(π - θ), (f t ^ 2 - deriv f t ^ 2) := fun f => by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [i1, i2, i2]
  have hb : (1 / 2) * (s * b (π - θ) * ⟪Lem1751.tipV θ (fun t => s * a t) (fun t => s * b t),
        v2 (π - θ)⟫ - s * b 0 * ⟪yPt θ (fun t => s * a t) (fun t => s * b t) (π - θ), v2 0⟫) +
      (1 / 2) * (s * a (π - θ) * ⟪yPt θ (fun t => s * a t) (fun t => s * b t) 0, v1 θ (π - θ)⟫ -
        s * a 0 * ⟪Lem1751.tipV θ (fun t => s * a t) (fun t => s * b t), v1 θ 0⟫) =
      s ^ 2 * ((1 / 2) * (b (π - θ) * ⟪Lem1751.tipV θ a b, v2 (π - θ)⟫ -
        b 0 * ⟪yPt θ a b (π - θ), v2 0⟫) +
        (1 / 2) * (a (π - θ) * ⟪yPt θ a b 0, v1 θ (π - θ)⟫ -
          a 0 * ⟪Lem1751.tipV θ a b, v1 θ 0⟫)) := by
    simp only [yPt, Lem1751.tipV, L1753.y1, L1753.y2, inner_v2', inner_v1', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hb]
  ring

/-- `DQ(d₀)[s L] = s DQ(d₀)[L]`. -/
theorem DQsupp_smul (θ s : ℝ) (a0 b0 a b : ℝ → ℝ) :
    DQsupp θ a0 b0 (fun t => s * a t) (fun t => s * b t) = s * DQsupp θ a0 b0 a b := by
  rw [DQsupp, DQsupp, y1_smul, y2_smul, deriv_const_mul_field', deriv_const_mul_field',
    deriv_const_mul_field', deriv_const_mul_field']
  have i1 : ∫ t in (0 : ℝ)..(π - θ), (L184.qd1 θ a0 b0 t * (s * deriv (L1753.y2 θ a b) t) +
      s * L1753.y1 θ a b t * deriv (L184.qd2 θ a0 b0) t -
      L184.qd2 θ a0 b0 t * (s * deriv (L1753.y1 θ a b) t) -
      s * L1753.y2 θ a b t * deriv (L184.qd1 θ a0 b0) t) =
      s * ∫ t in (0 : ℝ)..(π - θ), (L184.qd1 θ a0 b0 t * deriv (L1753.y2 θ a b) t +
        L1753.y1 θ a b t * deriv (L184.qd2 θ a0 b0) t -
        L184.qd2 θ a0 b0 t * deriv (L1753.y1 θ a b) t -
        L1753.y2 θ a b t * deriv (L184.qd1 θ a0 b0) t) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  have i2 : ∀ f0 f : ℝ → ℝ,
      ∫ t in (0 : ℝ)..(π - θ), (f0 t * (s * f t) - deriv f0 t * (s * deriv f t)) =
      s * ∫ t in (0 : ℝ)..(π - θ), (f0 t * f t - deriv f0 t * deriv f t) := fun f0 f => by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [i1, i2, i2]
  have hb : bndD θ a0 b0 (fun t => s * a t) (fun t => s * b t) = s * bndD θ a0 b0 a b := by
    simp only [bndD, yPt, Lem1751.tipV, L1753.y1, L1753.y2, inner_v2', inner_v1',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hb]
  ring

/-- `DQ(d₀)[L + L'] = DQ(d₀)[L] + DQ(d₀)[L']` for Lipschitz data. -/
theorem DQsupp_add {θ : ℝ} (_h0 : π / 2 < θ) (h1 : θ < π) {a0 b0 a b a' b' : ℝ → ℝ}
    (la0 : LipI (π - θ) a0) (lb0 : LipI (π - θ) b0) (la : LipI (π - θ) a) (lb : LipI (π - θ) b)
    (la' : LipI (π - θ) a') (lb' : LipI (π - θ) b') :
    DQsupp θ a0 b0 (fun t => a t + a' t) (fun t => b t + b' t) =
      DQsupp θ a0 b0 a b + DQsupp θ a0 b0 a' b' := by
  have hγ : 0 ≤ π - θ := by linarith
  have e1 : L1753.y1 θ (fun t => a t + a' t) (fun t => b t + b' t) =
      fun t => L1753.y1 θ a b t + L1753.y1 θ a' b' t := by
    funext t; simp only [L1753.y1]; ring
  have e2 : L1753.y2 θ (fun t => a t + a' t) (fun t => b t + b' t) =
      fun t => L1753.y2 θ a b t + L1753.y2 θ a' b' t := by
    funext t; simp only [L1753.y2]; ring
  have lq1 := P1851e.lipI_qd1 (θ := θ) la0 lb0
  have lq2 := P1851e.lipI_qd2 (θ := θ) la0 lb0
  have ly1 := lipI_y1 (θ := θ) la lb
  have ly2 := lipI_y2 (θ := θ) la lb
  have ly1' := lipI_y1 (θ := θ) la' lb'
  have ly2' := lipI_y2 (θ := θ) la' lb'
  have bm : ∀ {p1 p2 r1 r2 : ℝ → ℝ}, LipI (π - θ) p1 → LipI (π - θ) p2 → LipI (π - θ) r1 →
      LipI (π - θ) r2 → IntervalIntegrable (fun t => p1 t * deriv r2 t + r1 t * deriv p2 t -
        p2 t * deriv r1 t - r2 t * deriv p1 t) volume 0 (π - θ) := fun lp1 lp2 lr1 lr2 =>
    (((((BM.of_lip lp1).mul (BM.deriv lr2)).add ((BM.of_lip lr1).mul (BM.deriv lp2))).sub
      ((BM.of_lip lp2).mul (BM.deriv lr1))).sub ((BM.of_lip lr2).mul (BM.deriv lp1))).ii hγ
  have i1 : ∫ t in (0 : ℝ)..(π - θ),
      (L184.qd1 θ a0 b0 t * deriv (fun t => L1753.y2 θ a b t + L1753.y2 θ a' b' t) t +
        (L1753.y1 θ a b t + L1753.y1 θ a' b' t) * deriv (L184.qd2 θ a0 b0) t -
        L184.qd2 θ a0 b0 t * deriv (fun t => L1753.y1 θ a b t + L1753.y1 θ a' b' t) t -
        (L1753.y2 θ a b t + L1753.y2 θ a' b' t) * deriv (L184.qd1 θ a0 b0) t) =
      (∫ t in (0 : ℝ)..(π - θ), (L184.qd1 θ a0 b0 t * deriv (L1753.y2 θ a b) t +
        L1753.y1 θ a b t * deriv (L184.qd2 θ a0 b0) t -
        L184.qd2 θ a0 b0 t * deriv (L1753.y1 θ a b) t -
        L1753.y2 θ a b t * deriv (L184.qd1 θ a0 b0) t)) +
      ∫ t in (0 : ℝ)..(π - θ), (L184.qd1 θ a0 b0 t * deriv (L1753.y2 θ a' b') t +
        L1753.y1 θ a' b' t * deriv (L184.qd2 θ a0 b0) t -
        L184.qd2 θ a0 b0 t * deriv (L1753.y1 θ a' b') t -
        L1753.y2 θ a' b' t * deriv (L184.qd1 θ a0 b0) t) := by
    rw [← intervalIntegral.integral_add (bm lq1 lq2 ly1 ly2) (bm lq1 lq2 ly1' ly2')]
    refine integral_congr_ioo hγ ?_
    filter_upwards [ae_deriv_add hγ ly1 ly1', ae_deriv_add hγ ly2 ly2'] with t h1 h2 ht
    rw [h1 ht, h2 ht]
    ring
  have i2 : ∀ {f0 f g : ℝ → ℝ}, LipI (π - θ) f0 → LipI (π - θ) f → LipI (π - θ) g →
      ∫ t in (0 : ℝ)..(π - θ), (f0 t * (f t + g t) - deriv f0 t * deriv (fun t => f t + g t) t) =
        (∫ t in (0 : ℝ)..(π - θ), (f0 t * f t - deriv f0 t * deriv f t)) +
        ∫ t in (0 : ℝ)..(π - θ), (f0 t * g t - deriv f0 t * deriv g t) := by
    intro f0 f g l0 lf lg
    rw [← intervalIntegral.integral_add
      ((((BM.of_lip l0).mul (BM.of_lip lf)).sub ((BM.deriv l0).mul (BM.deriv lf))).ii hγ)
      ((((BM.of_lip l0).mul (BM.of_lip lg)).sub ((BM.deriv l0).mul (BM.deriv lg))).ii hγ)]
    refine integral_congr_ioo hγ ?_
    filter_upwards [ae_deriv_add hγ lf lg] with t h ht
    rw [h ht]
    ring
  have hb : bndD θ a0 b0 (fun t => a t + a' t) (fun t => b t + b' t) =
      bndD θ a0 b0 a b + bndD θ a0 b0 a' b' := by
    simp only [bndD, yPt, Lem1751.tipV, L1753.y1, L1753.y2, inner_v2', inner_v1',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [DQsupp, DQsupp, DQsupp, e1, e2, i1, i2 lb0 lb lb', i2 la0 la la', hb]
  ring

/-- **(17.14) on `C²` data with the endpoint conditions**, for the signed area `Q = Qd` of (17.13):
for `C²` `d₀ = (a₀, b₀)` with `a₀(γ) = b₀(0) = ½` and `C²` `L = (a, b)` with `a(γ) = b(0) = 0`,
`Q(d₀ + L) = Q(d₀) + DQ(d₀)[L] + Q₂(L)` with `Q₂ = L1753.Q2` the quadratic part of (17.13). -/
theorem eq1714_C2 {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a0 b0 a b : ℝ → ℝ}
    (ha0 : ContDiff ℝ 2 a0) (hb0 : ContDiff ℝ 2 b0) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (ha0γ : a0 (π - θ) = 1 / 2) (hb00 : b0 0 = 1 / 2) (haγ : a (π - θ) = 0) (hb0' : b 0 = 0) :
    Lem1751.Qd θ (fun t => a0 t + a t) (fun t => b0 t + b t) =
      Lem1751.Qd θ a0 b0 + DQsupp θ a0 b0 a b + L1753.Q2 θ a b := by
  rw [Qd_eq_Qsupp h0 h1 (ha0.add ha) (hb0.add hb) (by simp [ha0γ, haγ]) (by simp [hb00, hb0']),
    Qd_eq_Qsupp h0 h1 ha0 hb0 ha0γ hb00, Q2_eq_Q2supp h0 h1 ha.contDiffOn hb.contDiffOn haγ hb0']
  exact eq1714 h0 h1 (LipI.of_contDiff (ha0.of_le (by norm_num)))
    (LipI.of_contDiff (hb0.of_le (by norm_num))) (LipI.of_contDiff (ha.of_le (by norm_num)))
    (LipI.of_contDiff (hb.of_le (by norm_num)))

/-! ## `DQ(d₀)[L]` is the derivative of `Q` at `d₀` in the direction `L` -/

/-- Along the line `d₀ + s L`: `Q(d₀ + s L) = Q(d₀) + s DQ(d₀)[L] + s² Q₂(L)`. -/
theorem Qsupp_line {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a0 b0 a b : ℝ → ℝ}
    (la0 : LipI (π - θ) a0) (lb0 : LipI (π - θ) b0) (la : LipI (π - θ) a) (lb : LipI (π - θ) b)
    (s : ℝ) :
    Qsupp θ (fun t => a0 t + s * a t) (fun t => b0 t + s * b t) =
      Qsupp θ a0 b0 + (s * DQsupp θ a0 b0 a b + s ^ 2 * Q2supp θ a b) := by
  have := eq1714 h0 h1 la0 lb0 (la.const_mul s) (lb.const_mul s)
  rw [DQsupp_smul, Q2supp_smul] at this
  rw [this]; ring

/-- `DQ(d₀)[L]` is the derivative at `s = 0` of `s ↦ Q(d₀ + s L)`. -/
theorem hasDerivAt_Qsupp {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a0 b0 a b : ℝ → ℝ}
    (la0 : LipI (π - θ) a0) (lb0 : LipI (π - θ) b0) (la : LipI (π - θ) a) (lb : LipI (π - θ) b) :
    HasDerivAt (fun s => Qsupp θ (fun t => a0 t + s * a t) (fun t => b0 t + s * b t))
      (DQsupp θ a0 b0 a b) 0 := by
  have hf : (fun s => Qsupp θ (fun t => a0 t + s * a t) (fun t => b0 t + s * b t)) =
      fun s => Qsupp θ a0 b0 + (s * DQsupp θ a0 b0 a b + s ^ 2 * Q2supp θ a b) :=
    funext (Qsupp_line h0 h1 la0 lb0 la lb)
  rw [hf]
  have := (((hasDerivAt_id' (0 : ℝ)).mul_const (DQsupp θ a0 b0 a b)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Q2supp θ a b))).const_add (Qsupp θ a0 b0)
  simpa using this

/-- **Proposition 17.6.1(c) with the explicit linear term**: at the teardrop data `d_T`,
`DQ(d_T)[L] = 0` for every Lipschitz `L = (a, b)` with `a(γ) = b(0) = 0`. -/
theorem DQsupp_teardrop {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (la : LipI (π - θ) a) (lb : LipI (π - θ) b) (haγ : a (π - θ) = 0) (hb0 : b 0 = 0) :
    DQsupp θ (P1761.aT θ) (P1761.bT θ) a b = 0 := by
  have lA : LipI (π - θ) (P1761.aT θ) :=
    LipI.of_contDiff ((P1761.contDiff_aT θ).of_le (by norm_num))
  have lB : LipI (π - θ) (P1761.bT θ) :=
    LipI.of_contDiff ((P1761.contDiff_bT θ).of_le (by norm_num))
  have hd := hasDerivAt_Qsupp h0 h1 lA lB la lb
  have hE := ((P1761c.prop1761c h0 h1).2.1 a b la lb haγ hb0).2
  have heq :
      (fun s => Qsupp θ (fun t => P1761.aT θ t + s * a t) (fun t => P1761.bT θ t + s * b t)) =
      fun s => P1761c.EII θ (fun t => P1761.aT θ t + s * a t) (fun t => P1761.bT θ t + s * b t) :=
    funext fun s => Qsupp_eq_EII h0 h1 (lA.add (la.const_mul s)) (lB.add (lb.const_mul s))
      (by simp only [haγ, mul_zero, add_zero]; exact P1761c.aT_gamma h0 h1)
      (by simp only [hb0, mul_zero, add_zero]; exact P1761c.bT_zero h0 h1)
  rw [heq] at hd
  exact hd.unique hE

end AngledSofa.Paper.L1753X
