import SofaProof.Paper.Ch17_L1754
import SofaProof.Paper.Ch17_L1753

/-!
# Lemma 17.5.3 (Quadratic part) for Lipschitz data

**Lemma 17.5.3 (Quadratic part).** For `L = (a, b) ∈ H₀`, with `y, f, g` computed from `L` and
`λ = y₁(γ) − y₁(0) = (b(γ) − a(0))/s`,
`Q₂(L) = 3 J(y) − ½ ∫₀^γ (f² + g²) dt − (s/(4|c|)) λ²`.

`Ch17_L1753.lean` proves this for `C²` data (`L1753.lemma1753`), with `Q₂` the homogeneous quadratic
part of the signed area (17.13) (`L1753.Q2`). By Lemma 17.5.4 (`Ch17_L1754.lean`), (17.13) extends
continuously to `W^{1,2}` data with the same endpoint conditions as
`J(q) + I_{e₂}(b; q(γ), V) + I_{e₁}(a; V, q(0))`; its quadratic part (replace `w` by `0`, that is
`q` by `y`) is `Q2supp θ a b = J(y) + I_{e₂}(b; y(γ), V) + I_{e₁}(a; V, y(0))`. Following the
convention of `Ch09_L932W.lean`, `W^{1,2}` data are Lipschitz (`LipI`).

## Main results

* `lemma1753_lip`: Lemma 17.5.3 for Lipschitz `L = (a, b)` with `a(γ) = b(0) = 0`, with
  `Q₂ = Q2supp` (all other objects, `y`, `f`, `g`, `λ`, `J`, are those of `Ch17_L1753.lean`).
* `Q2_eq_Q2supp`: for `C²` data in `H₀`, `Q2supp` is the quadratic part `L1753.Q2` of (17.13).

## Proof

As in the printed proof via Lemma 17.5.2 and (8.7), but without second derivatives: almost
everywhere, `(a² − a'²) + (b² − b'²) = 2 y × y′ − (f² + g²) + (c (b² − a²)/s)′` (`alg_lip`, a
polynomial identity in the frame; the cofactors were found by computer algebra and are given to
`linear_combination`). Integrating, with `a(γ) = b(0) = 0`, the end terms of `I_{e₁}`, `I_{e₂}` and
the boundary term add up to the tip contribution `−s λ²/(4|c|)`.
-/

noncomputable section

namespace AngledSofa.Paper.L1753L

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Obtuse AngledSofa.Obtuse.Concavity
open AngledSofa.Paper.L1754
open scoped RealInnerProductSpace

/-- The outer corner `y = (a v₂ − b v₁)/s` of data `L = (a, b)` as a point. -/
def yPt (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ² := !₂[L1753.y1 θ a b t, L1753.y2 θ a b t]

/-- **`Q₂` on Lipschitz data**: the quadratic part of the expression of Lemma 17.5.4 (`w` replaced
by `0`, so `q` by `y`), `Q₂(L) = J(y) + I_{e₂}(b; y(γ), V) + I_{e₁}(a; V, y(0))`, with the tip
`V = ((a(0) + b(γ))/(2s), (b(γ) − a(0))/(2c))`. -/
def Q2supp (θ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  L1753.J (π - θ) (L1753.y1 θ a b) (L1753.y2 θ a b) +
    Ie2 (π - θ) b (yPt θ a b (π - θ)) (Lem1751.tipV θ a b) +
    Ie1 θ (π - θ) a (Lem1751.tipV θ a b) (yPt θ a b 0)

/-- The pointwise identity `(a² − a'²) + (b² − b'²) − 2 y × y′ + (f² + g²) = (c (b² − a²)/s)′`. -/
theorem alg_lip (s c st ct sT cT a a1 b b1 iv : ℝ) (hsT : sT = s * ct + c * st)
    (hcT : cT = c * ct - s * st) (hiv : s * iv = 1) (ht : st ^ 2 + ct ^ 2 = 1)
    (hs : s ^ 2 + c ^ 2 = 1) :
    (a ^ 2 - a1 ^ 2) + (b ^ 2 - b1 ^ 2) -
        2 * (((a * ct - b * cT) * iv) * ((a1 * st + a * ct - (b1 * sT + b * cT)) * iv) -
          ((a * st - b * sT) * iv) * ((a1 * ct - a * st - (b1 * cT - b * sT)) * iv)) +
        ((a1 + (b - c * a) * iv) ^ 2 + ((a - c * b) * iv - b1) ^ 2) =
      c * iv * (2 * b * b1 - 2 * a * a1) := by
  subst hsT hcT
  linear_combination (-a ^ 2 * iv * s - a ^ 2 + 2 * a * b1 * ct ^ 2 * iv + 2 * a * b1 * iv * st ^ 2 -
      2 * a1 * b * ct ^ 2 * iv - 2 * a1 * b * iv * st ^ 2 - b ^ 2 * iv * s - b ^ 2) * hiv +
    (-2 * a ^ 2 * iv ^ 2 + 4 * a * b * c * iv ^ 2 + 2 * a * b1 * iv - 2 * a1 * b * iv -
      2 * b ^ 2 * iv ^ 2) * ht +
    (a ^ 2 * iv ^ 2 - 2 * b ^ 2 * ct ^ 2 * iv ^ 2 - 2 * b ^ 2 * iv ^ 2 * st ^ 2 +
      b ^ 2 * iv ^ 2) * hs

variable {θ : ℝ}

/-- **Lemma 17.5.3 (Quadratic part)** for Lipschitz data. For `π/2 < θ < π` and Lipschitz
`L = (a, b)` on `[0, γ]` with `a(γ) = b(0) = 0` (`H₀` in the `W^{1,2}` convention), with `y, f, g`
computed from `L`: `λ = y₁(γ) − y₁(0) = (b(γ) − a(0))/s` and
`Q₂(L) = 3 J(y) − ½ ∫₀^γ (f² + g²) dt − (s/(4|c|)) λ²`, where `Q₂ = Q2supp` is the quadratic part
of the continuous extension of (17.13) given by Lemma 17.5.4. -/
theorem lemma1753_lip (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ} (la : LipI (π - θ) a)
    (lb : LipI (π - θ) b) (haγ : a (π - θ) = 0) (hb0 : b 0 = 0) :
    L1753.lam θ a b = L1753.y1 θ a b (π - θ) - L1753.y1 θ a b 0 ∧
    Q2supp θ a b = 3 * L1753.J (π - θ) (L1753.y1 θ a b) (L1753.y2 θ a b) -
      (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), (L1753.fL θ a b t ^ 2 + L1753.gL θ a b t ^ 2)) -
      sin θ / (4 * |cos θ|) * L1753.lam θ a b ^ 2 := by
  have hpi := pi_pos
  have hγ : 0 < π - θ := by linarith
  have hs0 : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) h1).ne'
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hθγ : θ + (π - θ) = π := by ring
  constructor
  · simp only [L1753.lam, L1753.y1, hθγ, cos_pi, haγ, hb0, cos_zero, add_zero]
    field_simp
    ring
  set γ := π - θ with hγdef
  set y1 := L1753.y1 θ a b with hy1
  set y2 := L1753.y2 θ a b with hy2
  have ly1 : LipI γ y1 := P1851e.lipI_yL1 (θ := θ) la lb
  have ly2 : LipI γ y2 := P1851e.lipI_yL2 (θ := θ) la lb
  set iv := (sin θ)⁻¹ with hiv
  have hiv1 : sin θ * iv = 1 := mul_inv_cancel₀ hs0
  set fd : ℝ → ℝ := fun t => deriv a t + (b t - cos θ * a t) * iv with hfd
  set gd : ℝ → ℝ := fun t => (a t - cos θ * b t) * iv - deriv b t with hgd
  -- the arms with `deriv` in place of `derivWithin`
  have hfg : ∫ t in (0 : ℝ)..γ, (L1753.fL θ a b t ^ 2 + L1753.gL θ a b t ^ 2) =
      ∫ t in (0 : ℝ)..γ, (fd t ^ 2 + gd t ^ 2) := by
    refine L1753.integral_congr_Ioo hγ.le fun t ht => ?_
    have hn : Icc 0 γ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    simp only [L1753.fL, L1753.gL, L1753.d1, ← hγdef, derivWithin_of_mem_nhds hn, fd, gd,
      div_eq_mul_inv]
    rfl
  -- the potential `G = c (b² − a²)/s`
  set G : ℝ → ℝ := fun t => cos θ * iv * (b t ^ 2 - a t ^ 2) with hG
  have lG : LipI γ G := LipI.const_mul (cos θ * iv)
    ((Identity.lipI_pow lb 2).sub (Identity.lipI_pow la 2))
  set F1 : ℝ → ℝ := fun t => a t ^ 2 - deriv a t ^ 2 with hF1
  set F2 : ℝ → ℝ := fun t => b t ^ 2 - deriv b t ^ 2 with hF2
  set F3 : ℝ → ℝ := fun t => y1 t * deriv y2 t - y2 t * deriv y1 t with hF3
  set F4 : ℝ → ℝ := fun t => fd t ^ 2 + gd t ^ 2 with hF4
  have hd : ∀ᵐ t, t ∈ Ioo 0 γ → HasDerivAt G (F1 t + F2 t - 2 * F3 t + F4 t) t := by
    filter_upwards [la.ae_diff hγ.le, lb.ae_diff hγ.le] with t ha hb ht
    have A := (ha ht).hasDerivAt
    have B := (hb ht).hasDerivAt
    have dY1 : deriv y1 t = (deriv a t * cos t - a t * sin t -
        (deriv b t * cos (θ + t) - b t * sin (θ + t))) * iv := by
      have := (((A.mul (hasDerivAt_cos t)).sub (B.mul (Identity.hasDerivAt_cos_add θ t))).div_const
        (sin θ))
      have h' : HasDerivAt y1 _ t := this.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [h'.deriv]; simp only [iv, div_eq_mul_inv]; ring
    have dY2 : deriv y2 t = (deriv a t * sin t + a t * cos t -
        (deriv b t * sin (θ + t) + b t * cos (θ + t))) * iv := by
      have := (((A.mul (hasDerivAt_sin t)).sub (B.mul (Identity.hasDerivAt_sin_add θ t))).div_const
        (sin θ))
      have h' : HasDerivAt y2 _ t := this.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [h'.deriv]; simp only [iv, div_eq_mul_inv]
    have hGd := ((B.pow 2).sub (A.pow 2)).const_mul (cos θ * iv)
    refine hGd.congr_deriv ?_
    have key := alg_lip (sin θ) (cos θ) (sin t) (cos t) (sin (θ + t)) (cos (θ + t)) (a t)
      (deriv a t) (b t) (deriv b t) iv (by rw [sin_add]) (by rw [cos_add]) hiv1
      (sin_sq_add_cos_sq t) (sin_sq_add_cos_sq θ)
    simp only [F1, F2, F3, F4, fd, gd, dY1, dY2, y1, y2, L1753.y1, L1753.y2, div_eq_mul_inv]
    rw [← hiv]
    linear_combination -key
  have hF := Concavity.ftc hγ.le lG hd
  have b1 : BM γ F1 := ((BM.of_lip la).pow 2).sub ((BM.deriv la).pow 2)
  have b2 : BM γ F2 := ((BM.of_lip lb).pow 2).sub ((BM.deriv lb).pow 2)
  have b3 : BM γ F3 := ((BM.of_lip ly1).mul (BM.deriv ly2)).sub ((BM.of_lip ly2).mul (BM.deriv ly1))
  have bf : BM γ fd := (BM.deriv la).add
    (((BM.of_lip lb).sub ((BM.of_lip la).const_mul (cos θ))).mul (BM.const γ iv))
  have bg : BM γ gd := ((((BM.of_lip la).sub ((BM.of_lip lb).const_mul (cos θ))).mul
    (BM.const γ iv))).sub (BM.deriv lb)
  have b4 : BM γ F4 := (bf.pow 2).add (bg.pow 2)
  have hsplit : ∫ t in (0 : ℝ)..γ, (F1 t + F2 t - 2 * F3 t + F4 t) =
      (∫ t in (0 : ℝ)..γ, F1 t) + (∫ t in (0 : ℝ)..γ, F2 t) - 2 * (∫ t in (0 : ℝ)..γ, F3 t) +
        ∫ t in (0 : ℝ)..γ, F4 t := by
    rw [intervalIntegral.integral_add (((b1.add b2).sub (b3.const_mul 2)).ii hγ.le) (b4.ii hγ.le),
      intervalIntegral.integral_sub ((b1.add b2).ii hγ.le) ((b3.const_mul 2).ii hγ.le),
      intervalIntegral.integral_add (b1.ii hγ.le) (b2.ii hγ.le),
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hF
  rw [Q2supp, Ie2_eq, Ie1_eq, hfg, inner_v2', inner_v2', inner_v1', inner_v1', haγ, hb0]
  have hJ : L1753.J γ y1 y2 = (1 / 2) * ∫ t in (0 : ℝ)..γ, F3 t := rfl
  rw [hJ]
  simp only [F1, F2, F4] at hF
  simp only [G, haγ, hb0, γ] at hF
  rw [abs_of_neg hc]
  simp only [L1753.lam, Lem1751.tipV, Matrix.cons_val_zero, Matrix.cons_val_one, cos_zero,
    sin_zero, add_zero, γ, cos_pi_sub, sin_pi_sub]
  generalize (∫ t in (0 : ℝ)..γ, F3 t) = I3 at hF ⊢
  generalize (∫ t in (0 : ℝ)..γ, (fd t ^ 2 + gd t ^ 2)) = I4 at hF ⊢
  generalize (∫ t in (0 : ℝ)..γ, (a t ^ 2 - deriv a t ^ 2)) = I1 at hF ⊢
  generalize (∫ t in (0 : ℝ)..γ, (b t ^ 2 - deriv b t ^ 2)) = I2 at hF ⊢
  have hc' := hc.ne
  simp only [iv] at hF
  field_simp
  field_simp at hF
  linear_combination (8 * cos θ) * hF + 4 * (b (π - θ) - a 0) ^ 2 * sin_sq_add_cos_sq θ

/-- For `C²` data in `H₀`, `Q2supp` is the homogeneous quadratic part `Q₂` of the signed area
(17.13) (`L1753.Q2`): the extension of Lemma 17.5.4 restricts to `Q₂` on smooth data. -/
theorem Q2_eq_Q2supp (h0 : π / 2 < θ) (h1 : θ < π) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc 0 (π - θ))) (hb : ContDiffOn ℝ 2 b (Icc 0 (π - θ)))
    (haγ : a (π - θ) = 0) (hb0 : b 0 = 0) : L1753.Q2 θ a b = Q2supp θ a b := by
  rw [(L1753.lemma1753 h0 h1 ha hb haγ hb0).2, (lemma1753_lip h0 h1
    (LipI.of_contDiffOn (ha.of_le (by norm_num))) (LipI.of_contDiffOn (hb.of_le (by norm_num)))
    haγ hb0).2]

end AngledSofa.Paper.L1753L
