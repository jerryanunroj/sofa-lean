import SofaProof.Acute.Interfaces2
import SofaProof.Acute.Conc96Cap

/-!
# Lemma 9.3.2 (An arc with prescribed endpoints)

Let `a < b`, `h = h_K`, and let `Z_a = P`, `Z_b = Q` lie on the support lines `ℓ(a, h(a))` and
`ℓ(b, h(b))`. Join `P` to `v⁺_K(a)`, follow the convex arc `u^{a,b}_K`, and join `v⁻_K(b)` to `Q`.
**Lemma 9.3.2** says the signed area `J` of this path is
`I_{a,b}(h; P, Q) = ½ ∫_a^b (h² − h'²) dψ + ½ [h(ψ) Z_ψ · v_ψ]_a^b` (9.1).
For `C²` data the same formula gives the signed area of the curve `h u_ψ + h' v_ψ` with the same
joins, even if `h + h''` changes sign. Vary the data affinely, keeping the endpoints on the
respective lines. If initially `P = v⁺_K(a)` and `Q = v⁻_K(b)`, then
`İ_{a,b} = ∫_{(a,b)} ḣ dσ_K + ½ [Z_ψ × Ż_ψ]_a^b`. For the whole body,
`d|K|/dλ = ∫_{S¹} ḣ dσ_K` along a Minkowski segment.

This file proves:

* `lemma932_body`: (9.1) for every compact nonempty `K` (the path's `J` is the sum
  `J(P, v⁺_K(a)) + J(u^{a,b}_K) + J(v⁻_K(b), Q)`, with `J(u^{a,b}_K) = ½ ∫_{(a,b)} h dσ_K` as in
  Theorem 9.3.1, `Acute.arcJ`);
* `lemma932_smooth`: the `C²` statement, for the curve `c = h u + h' v`, with no sign condition;
* `lemma932_quadratic`: `I_{a,b}` is a quadratic form along affine lines of Lipschitz data;
* `lemma932_variation_smooth`: the variation formula for `C²` data (with `dσ = (h + h'') dψ`);
* `lemma932_variation`: the variation formula for a convex body `K` and the direction
  `ḣ = h_L − h_K` of the Minkowski segment toward a compact nonempty `L`;
* `lemma932_area_variation`: the whole-body formula, as the right derivative at `λ = 0` of
  `|(1 − λ) K + λ L|`.

**Continuity** of `I_{a,b}` as a quadratic form for the `W^{1,2}(a, b)` norm (the one-dimensional
trace bound) is in `Ch09_L932W.lean` (`lemma932W_continuity`, `lemma932W_continuous`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter
open scoped RealInnerProductSpace Interval Topology

/-- `I_{a,b}(h; P, Q) = ½ ∫_a^b (h² − h'²) + ½ (h(b) Q · v_b − h(a) P · v_a)` (equation (9.1)). -/
def lemma932I (a b : ℝ) (h : ℝ → ℝ) (P Q : ℝ²) : ℝ :=
  (1 / 2) * (∫ ψ in a..b, (h ψ ^ 2 - deriv h ψ ^ 2)) +
    (1 / 2) * (h b * ⟪Q, v b⟫ - h a * ⟪P, v a⟫)

/-! ## Frame identities -/

/-- `p × q = (p · u_t)(q · v_t) − (p · v_t)(q · u_t)` for every `t`. -/
theorem lemma932_cross_frame (p q : ℝ²) (t : ℝ) :
    Acute.cross p q = ⟪p, u t⟫ * ⟪q, v t⟫ - ⟪p, v t⟫ * ⟪q, u t⟫ := by
  simp only [Acute.cross, inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one]
  linear_combination (p 0 * q 1 - p 1 * q 0) * (sin_sq_add_cos_sq t).symm

theorem lemma932_inner_comb (x y : ℝ) (t : ℝ) :
    ⟪x • u t + y • v t, u t⟫ = x ∧ ⟪x • u t + y • v t, v t⟫ = y := by
  simp only [inner_add_left, inner_smul_left, inner_u_u, inner_v_v, inner_v_u, RCLike.conj_to_real]
  have h : ⟪u t, v t⟫ = 0 := by rw [real_inner_comm]; exact inner_v_u t
  rw [h]
  constructor <;> ring

/-- A measurable function bounded by a constant is interval integrable. -/
theorem lemma932_intervalIntegrable_of_bound {F : ℝ → ℝ} (hF : Measurable F) (C : ℝ)
    (hC : ∀ t, |F t| ≤ C) (a b : ℝ) : IntervalIntegrable F volume a b := by
  refine ⟨?_, ?_⟩ <;>
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hF.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hC t)

theorem lemma932_ii_deriv_mul {f g : ℝ → ℝ} {Lf Lg : NNReal} (hf : LipschitzWith Lf f)
    (hg : LipschitzWith Lg g) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv f t * deriv g t) volume a b := by
  refine lemma932_intervalIntegrable_of_bound ((measurable_deriv f).mul (measurable_deriv g))
    (Lf * Lg) (fun t => ?_) a b
  have h1 := norm_deriv_le_of_lipschitz (x₀ := t) hf
  have h2 := norm_deriv_le_of_lipschitz (x₀ := t) hg
  rw [Real.norm_eq_abs] at h1 h2
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) Lf.2

/-! ## The formula (9.1) for a convex body -/

/-- **Lemma 9.3.2**, the formula (9.1) for a convex body. For compact nonempty `K`, `a < b`,
and `P`, `Q` on the support lines at `a` and `b`, the signed area of the path
`P → v⁺_K(a) → u^{a,b}_K → v⁻_K(b) → Q` is `I_{a,b}(h_K; P, Q)`. -/
theorem lemma932_body {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b)
    {P Q : ℝ²} (hP : ⟪P, u a⟫ = supportFn K a) (hQ : ⟪Q, u b⟫ = supportFn K b) :
    Acute.segJ P (vtxP K a) + Acute.arcJ K a b + Acute.segJ (vtxM K b) Q =
      lemma932I a b (supportFn K) P Q := by
  have h1 := two_mul_convJ_eq hK hne hab
  have hint : ∫ t in a..b, (supportFn K t ^ 2 - edgeMax K t ^ 2) =
      ∫ t in a..b, (supportFn K t ^ 2 - deriv (supportFn K) t ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_deriv_supportFn hK hne] with t ht _
    rw [ht]
  obtain ⟨hPu, hPv⟩ := lemma932_inner_comb (supportFn K a) (edgeMax K a) a
  obtain ⟨hMu, hMv⟩ := lemma932_inner_comb (supportFn K b) (edgeMin K b) b
  have eP : Acute.segJ P (vtxP K a) = (1 / 2) * (supportFn K a * edgeMax K a -
      ⟪P, v a⟫ * supportFn K a) := by
    rw [Acute.segJ, lemma932_cross_frame P (vtxP K a) a, vtxP, hPu, hPv, hP]
  have eQ : Acute.segJ (vtxM K b) Q = (1 / 2) * (supportFn K b * ⟪Q, v b⟫ -
      edgeMin K b * supportFn K b) := by
    rw [Acute.segJ, lemma932_cross_frame (vtxM K b) Q b, vtxM, hMu, hMv, hQ]
  have eJ : Acute.arcJ K a b = convJ K a b := by
    rw [Acute.arcJ, convJ]; ring
  rw [eP, eQ, eJ, lemma932I, ← hint]
  linear_combination (1 / 2 : ℝ) * h1

/-! ## The formula (9.1) for `C²` data -/

/-- **Lemma 9.3.2** for `C²` data: for `h` with `h' = Dh`, `h'' = Dh'` continuous, the curve
`c = h u_ψ + h' v_ψ`, joined to `P` at `a` and to `Q` at `b` (on the support lines), has signed
area `I_{a,b}(h; P, Q)`. No sign condition on `h + h''` is needed. -/
theorem lemma932_smooth {h h' h'' : ℝ → ℝ} (hd : ∀ ψ, HasDerivAt h (h' ψ) ψ)
    (hd2 : ∀ ψ, HasDerivAt h' (h'' ψ) ψ) (hc : Continuous h'') {a b : ℝ} {P Q : ℝ²}
    (hP : ⟪P, u a⟫ = h a) (hQ : ⟪Q, u b⟫ = h b) :
    Acute.segJ P (h a • u a + h' a • v a) +
        Acute.curveJ (fun ψ => h ψ • u ψ + h' ψ • v ψ) a b +
        Acute.segJ (h b • u b + h' b • v b) Q =
      lemma932I a b h P Q := by
  have hcd : ∀ ψ, HasDerivAt (fun ψ => h ψ • u ψ + h' ψ • v ψ) ((h ψ + h'' ψ) • v ψ) ψ := by
    intro ψ
    have := ((hd ψ).smul (hasDerivAt_u ψ)).add ((hd2 ψ).smul (hasDerivAt_v ψ))
    refine this.congr_deriv ?_
    module
  have hderiv : ∀ ψ, deriv h ψ = h' ψ := fun ψ => (hd ψ).deriv
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun ψ => (hd ψ).continuousAt
  have hcont' : Continuous h' := continuous_iff_continuousAt.2 fun ψ => (hd2 ψ).continuousAt
  have hint : ∀ ψ, Acute.cross (h ψ • u ψ + h' ψ • v ψ)
      (deriv (fun ψ => h ψ • u ψ + h' ψ • v ψ) ψ) = h ψ ^ 2 + h ψ * h'' ψ := by
    intro ψ
    rw [(hcd ψ).deriv, Acute.Conc96.cross_smul_right, Acute.cross_v,
      (lemma932_inner_comb (h ψ) (h' ψ) ψ).1]
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hd x) (fun x _ => hd2 x) (hcont'.intervalIntegrable a b)
    (hc.intervalIntegrable a b)
  have i1 : IntervalIntegrable (fun ψ => h ψ ^ 2) volume a b :=
    (hcont.pow 2).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun ψ => h ψ * h'' ψ) volume a b :=
    (hcont.mul hc).intervalIntegrable a b
  have i3 : IntervalIntegrable (fun ψ => h' ψ ^ 2) volume a b :=
    (hcont'.pow 2).intervalIntegrable a b
  have hcJ : Acute.curveJ (fun ψ => h ψ • u ψ + h' ψ • v ψ) a b =
      (1 / 2) * ((∫ ψ in a..b, h ψ ^ 2) + (h b * h' b - h a * h' a -
        ∫ ψ in a..b, h' ψ * h' ψ)) := by
    rw [Acute.curveJ]
    simp only [hint]
    rw [intervalIntegral.integral_add i1 i2, hibp]
  obtain ⟨hau, hav⟩ := lemma932_inner_comb (h a) (h' a) a
  obtain ⟨hbu, hbv⟩ := lemma932_inner_comb (h b) (h' b) b
  have eP : Acute.segJ P (h a • u a + h' a • v a) = (1 / 2) * (h a * h' a - ⟪P, v a⟫ * h a) := by
    rw [Acute.segJ, lemma932_cross_frame P _ a, hau, hav, hP]
  have eQ : Acute.segJ (h b • u b + h' b • v b) Q = (1 / 2) * (h b * ⟪Q, v b⟫ - h' b * h b) := by
    rw [Acute.segJ, lemma932_cross_frame _ Q b, hbu, hbv, hQ]
  rw [eP, eQ, hcJ, lemma932I]
  simp only [hderiv]
  rw [intervalIntegral.integral_sub i1 i3]
  have : ∫ ψ in a..b, h' ψ * h' ψ = ∫ ψ in a..b, h' ψ ^ 2 := by
    congr 1; funext ψ; ring
  rw [this]
  ring

/-! ## `I_{a,b}` is quadratic -/

/-- **`I_{a,b}` is a quadratic form**: along an affine line of Lipschitz data
`(h + λ k, P + λ P', Q + λ Q')`, `I_{a,b}` is a polynomial of degree at most two in `λ`. -/
theorem lemma932_quadratic {h k : ℝ → ℝ} {Lh Lk : NNReal} (hh : LipschitzWith Lh h)
    (hk : LipschitzWith Lk k) (a b : ℝ) (P P' Q Q' : ℝ²) :
    ∃ A B C : ℝ, ∀ l : ℝ,
      lemma932I a b (fun ψ => h ψ + l * k ψ) (P + l • P') (Q + l • Q') = A + B * l + C * l ^ 2 := by
  have i1 : IntervalIntegrable (fun ψ => h ψ ^ 2 - deriv h ψ ^ 2) volume a b := by
    have := (hh.continuous.pow 2).intervalIntegrable (μ := volume) a b
    refine this.sub ((lemma932_ii_deriv_mul hh hh a b).congr ?_)
    exact fun t _ => by ring
  have i2 : IntervalIntegrable (fun ψ => h ψ * k ψ - deriv h ψ * deriv k ψ) volume a b :=
    ((hh.continuous.mul hk.continuous).intervalIntegrable a b).sub
      (lemma932_ii_deriv_mul hh hk a b)
  have i3 : IntervalIntegrable (fun ψ => k ψ ^ 2 - deriv k ψ ^ 2) volume a b := by
    have := (hk.continuous.pow 2).intervalIntegrable (μ := volume) a b
    refine this.sub ((lemma932_ii_deriv_mul hk hk a b).congr ?_)
    exact fun t _ => by ring
  refine ⟨lemma932I a b h P Q,
    (∫ ψ in a..b, (h ψ * k ψ - deriv h ψ * deriv k ψ)) +
      (1 / 2) * (k b * ⟪Q, v b⟫ + h b * ⟪Q', v b⟫ - k a * ⟪P, v a⟫ - h a * ⟪P', v a⟫),
    (1 / 2) * (∫ ψ in a..b, (k ψ ^ 2 - deriv k ψ ^ 2)) +
      (1 / 2) * (k b * ⟪Q', v b⟫ - k a * ⟪P', v a⟫), fun l => ?_⟩
  have hae : ∀ᵐ ψ ∂volume, ψ ∈ Ι a b →
      (h ψ + l * k ψ) ^ 2 - deriv (fun ψ => h ψ + l * k ψ) ψ ^ 2 =
        (h ψ ^ 2 - deriv h ψ ^ 2) + 2 * l * (h ψ * k ψ - deriv h ψ * deriv k ψ) +
          l ^ 2 * (k ψ ^ 2 - deriv k ψ ^ 2) := by
    filter_upwards [hh.ae_differentiableAt, hk.ae_differentiableAt] with ψ h1 h2 _
    rw [deriv_fun_add h1 (h2.const_mul l), deriv_const_mul _ h2]
    ring
  simp only [lemma932I]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add
    (i1.add (i2.const_mul (2 * l))) (i3.const_mul (l ^ 2)),
    intervalIntegral.integral_add i1 (i2.const_mul (2 * l)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-! ## The variation formula -/

/-- **Lemma 9.3.2, the variation for `C²` data.** Let `h` be `C²` and `η` be `C¹` (in particular
`C²` data), with `P = c(a)` and
`Q = c(b)` the end points of `c = h u + h' v`, and vary affinely,
`(h + λ η, P + λ P', Q + λ Q')`, keeping the endpoints on the respective lines
(`P' · u_a = η(a)`, `Q' · u_b = η(b)`). Then
`d/dλ|₀ I_{a,b} = ∫_a^b η (h + h'') dψ + ½ (Q × Q' − P × P')`. -/
theorem lemma932_variation_smooth {h h' h'' η η' : ℝ → ℝ}
    (hd : ∀ ψ, HasDerivAt h (h' ψ) ψ) (hd2 : ∀ ψ, HasDerivAt h' (h'' ψ) ψ) (hc : Continuous h'')
    (ed : ∀ ψ, HasDerivAt η (η' ψ) ψ) (econt' : Continuous η') (a b : ℝ) {P' Q' : ℝ²} (hP' : ⟪P', u a⟫ = η a)
    (hQ' : ⟪Q', u b⟫ = η b) :
    HasDerivAt (fun l => lemma932I a b (fun ψ => h ψ + l * η ψ)
        ((h a • u a + h' a • v a) + l • P') ((h b • u b + h' b • v b) + l • Q'))
      ((∫ ψ in a..b, η ψ * (h ψ + h'' ψ)) +
        (1 / 2) * (Acute.cross (h b • u b + h' b • v b) Q' -
          Acute.cross (h a • u a + h' a • v a) P')) 0 := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun ψ => (hd ψ).continuousAt
  have hcont' : Continuous h' := continuous_iff_continuousAt.2 fun ψ => (hd2 ψ).continuousAt
  have econt : Continuous η := continuous_iff_continuousAt.2 fun ψ => (ed ψ).continuousAt
  set P := h a • u a + h' a • v a
  set Q := h b • u b + h' b • v b
  have hD : ∀ l ψ, deriv (fun ψ => h ψ + l * η ψ) ψ = h' ψ + l * η' ψ := fun l ψ =>
    ((hd ψ).add ((ed ψ).const_mul l)).deriv
  have ihh : IntervalIntegrable (fun ψ => h ψ ^ 2 - h' ψ ^ 2) volume a b :=
    ((hcont.pow 2).sub (hcont'.pow 2)).intervalIntegrable a b
  have ihe : IntervalIntegrable (fun ψ => h ψ * η ψ - h' ψ * η' ψ) volume a b :=
    ((hcont.mul econt).sub (hcont'.mul econt')).intervalIntegrable a b
  have iee : IntervalIntegrable (fun ψ => η ψ ^ 2 - η' ψ ^ 2) volume a b :=
    ((econt.pow 2).sub (econt'.pow 2)).intervalIntegrable a b
  set B := (∫ ψ in a..b, (h ψ * η ψ - h' ψ * η' ψ)) +
    (1 / 2) * (η b * ⟪Q, v b⟫ + h b * ⟪Q', v b⟫ - η a * ⟪P, v a⟫ - h a * ⟪P', v a⟫)
  set C := (1 / 2) * (∫ ψ in a..b, (η ψ ^ 2 - η' ψ ^ 2)) +
    (1 / 2) * (η b * ⟪Q', v b⟫ - η a * ⟪P', v a⟫)
  have hpoly : ∀ l, lemma932I a b (fun ψ => h ψ + l * η ψ) (P + l • P') (Q + l • Q') =
      lemma932I a b h P Q + B * l + C * l ^ 2 := by
    intro l
    simp only [lemma932I, hD, (fun ψ => (hd ψ).deriv : ∀ ψ, deriv h ψ = h' ψ)]
    have e : (fun ψ => (h ψ + l * η ψ) ^ 2 - (h' ψ + l * η' ψ) ^ 2) =
        fun ψ => (h ψ ^ 2 - h' ψ ^ 2) + 2 * l * (h ψ * η ψ - h' ψ * η' ψ) +
          l ^ 2 * (η ψ ^ 2 - η' ψ ^ 2) := by funext ψ; ring
    rw [e, intervalIntegral.integral_add (ihh.add (ihe.const_mul (2 * l))) (iee.const_mul (l ^ 2)),
      intervalIntegral.integral_add ihh (ihe.const_mul (2 * l)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [B, C, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hpd : HasDerivAt (fun l : ℝ => lemma932I a b h P Q + B * l + C * l ^ 2) B 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul B).const_add (lemma932I a b h P Q) |>.add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul C)
    refine this.congr_deriv ?_
    simp
  have hfun : (fun l => lemma932I a b (fun ψ => h ψ + l * η ψ) (P + l • P') (Q + l • Q')) =
      fun l => lemma932I a b h P Q + B * l + C * l ^ 2 := funext hpoly
  rw [hfun]
  refine hpd.congr_deriv ?_
  -- integrate `h' η'` by parts and identify the endpoint terms
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hd x) (fun x _ => ed x) (hcont'.intervalIntegrable a b)
    (econt'.intervalIntegrable a b)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => ed x) (fun x _ => hd2 x) (econt'.intervalIntegrable a b)
    (hc.intervalIntegrable a b)
  obtain ⟨hau, hav⟩ := lemma932_inner_comb (h a) (h' a) a
  obtain ⟨hbu, hbv⟩ := lemma932_inner_comb (h b) (h' b) b
  have i1 : IntervalIntegrable (fun ψ => h ψ * η ψ) volume a b :=
    (hcont.mul econt).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun ψ => h' ψ * η' ψ) volume a b :=
    (hcont'.mul econt').intervalIntegrable a b
  have i3 : IntervalIntegrable (fun ψ => η ψ * h ψ) volume a b :=
    (econt.mul hcont).intervalIntegrable a b
  have i4 : IntervalIntegrable (fun ψ => η ψ * h'' ψ) volume a b :=
    (econt.mul hc).intervalIntegrable a b
  have e2 : ∫ ψ in a..b, η ψ * (h ψ + h'' ψ) =
      (∫ ψ in a..b, η ψ * h ψ) + ∫ ψ in a..b, η ψ * h'' ψ := by
    rw [← intervalIntegral.integral_add i3 i4]; congr 1; funext ψ; ring
  have e3 : ∫ ψ in a..b, η ψ * h ψ = ∫ ψ in a..b, h ψ * η ψ := by
    congr 1; funext ψ; ring
  have e4 : ∫ ψ in a..b, h' ψ * η' ψ = ∫ ψ in a..b, η' ψ * h' ψ := by
    congr 1; funext ψ; ring
  simp only [B]
  rw [intervalIntegral.integral_sub i1 i2, e2, e3, e4, lemma932_cross_frame Q Q' b,
    lemma932_cross_frame P P' a, hau, hav, hbu, hbv, hP', hQ']
  -- `∫ h' η' = [h' η] − ∫ h'' η`, i.e. `hibp2` read backward
  linear_combination (-1 : ℝ) * hibp2

/-- **Lemma 9.3.2, the variation for a convex body.** Let `K, L` be compact and nonempty,
`h = h_K`, `ḣ = h_L − h_K` (the direction of the Minkowski segment from `K` to `L`), `a < b`, and
start at the contacts `P = v⁺_K(a)`, `Q = v⁻_K(b)`. Vary affinely,
`(h + λ ḣ, P + λ P', Q + λ Q')`, keeping the endpoints on the respective lines
(`P' · u_a = ḣ(a)`, `Q' · u_b = ḣ(b)`). Then
`d/dλ|₀ I_{a,b} = ∫_{(a,b)} ḣ dσ_K + ½ (Q × Q' − P × P')`. -/
theorem lemma932_variation {K L : Set ℝ²} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty) {a b : ℝ} (hab : a < b) {P' Q' : ℝ²}
    (hP' : ⟪P', u a⟫ = supportFn L a - supportFn K a)
    (hQ' : ⟪Q', u b⟫ = supportFn L b - supportFn K b) :
    HasDerivAt (fun l => lemma932I a b
        (fun ψ => supportFn K ψ + l * (supportFn L ψ - supportFn K ψ))
        (vtxP K a + l • P') (vtxM K b + l • Q'))
      ((∫ ψ in Ioo a b, (supportFn L ψ - supportFn K ψ) ∂(sigmaK K)) +
        (1 / 2) * (Acute.cross (vtxM K b) Q' - Acute.cross (vtxP K a) P')) 0 := by
  obtain ⟨RK, hRK0, hRK⟩ := exists_radius hK hKne
  obtain ⟨RL, hRL0, hRL⟩ := exists_radius hL hLne
  have lK := lipschitzWith_supportFn hK hKne hRK0 hRK
  have lL := lipschitzWith_supportFn hL hLne hRL0 hRL
  have lη := lL.sub lK
  set h := supportFn K
  set η : ℝ → ℝ := fun ψ => supportFn L ψ - supportFn K ψ with hη
  have lη' : LipschitzWith (Real.toNNReal RL + Real.toNNReal RK) η := lη
  obtain ⟨A, B, C, hABC⟩ := lemma932_quadratic lK lη' a b (vtxP K a) P' (vtxM K b) Q'
  -- the explicit linear coefficient
  set B' := (∫ ψ in a..b, (h ψ * η ψ - deriv h ψ * deriv η ψ)) +
    (1 / 2) * (η b * ⟪vtxM K b, v b⟫ + h b * ⟪Q', v b⟫ - η a * ⟪vtxP K a, v a⟫ -
      h a * ⟪P', v a⟫)
  have hpoly : ∀ l, lemma932I a b (fun ψ => h ψ + l * η ψ) (vtxP K a + l • P')
      (vtxM K b + l • Q') = lemma932I a b h (vtxP K a) (vtxM K b) + B' * l +
        ((1 / 2) * (∫ ψ in a..b, (η ψ ^ 2 - deriv η ψ ^ 2)) +
          (1 / 2) * (η b * ⟪Q', v b⟫ - η a * ⟪P', v a⟫)) * l ^ 2 := by
    intro l
    have i1 : IntervalIntegrable (fun ψ => h ψ ^ 2 - deriv h ψ ^ 2) volume a b := by
      have := (lK.continuous.pow 2).intervalIntegrable (μ := volume) a b
      refine this.sub ((lemma932_ii_deriv_mul lK lK a b).congr ?_)
      exact fun t _ => by ring
    have i2 : IntervalIntegrable (fun ψ => h ψ * η ψ - deriv h ψ * deriv η ψ) volume a b :=
      ((lK.continuous.mul lη'.continuous).intervalIntegrable a b).sub
        (lemma932_ii_deriv_mul lK lη' a b)
    have i3 : IntervalIntegrable (fun ψ => η ψ ^ 2 - deriv η ψ ^ 2) volume a b := by
      have := (lη'.continuous.pow 2).intervalIntegrable (μ := volume) a b
      refine this.sub ((lemma932_ii_deriv_mul lη' lη' a b).congr ?_)
      exact fun t _ => by ring
    have hae : ∀ᵐ ψ ∂volume, ψ ∈ Ι a b →
        (h ψ + l * η ψ) ^ 2 - deriv (fun ψ => h ψ + l * η ψ) ψ ^ 2 =
          (h ψ ^ 2 - deriv h ψ ^ 2) + 2 * l * (h ψ * η ψ - deriv h ψ * deriv η ψ) +
            l ^ 2 * (η ψ ^ 2 - deriv η ψ ^ 2) := by
      filter_upwards [lK.ae_differentiableAt, lη'.ae_differentiableAt] with ψ h1 h2 _
      rw [deriv_fun_add h1 (h2.const_mul l), deriv_const_mul _ h2]
      ring
    simp only [lemma932I]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add
      (i1.add (i2.const_mul (2 * l))) (i3.const_mul (l ^ 2)),
      intervalIntegral.integral_add i1 (i2.const_mul (2 * l)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [B', inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hfun : (fun l => lemma932I a b (fun ψ => h ψ + l * η ψ) (vtxP K a + l • P')
      (vtxM K b + l • Q')) = fun l => lemma932I a b h (vtxP K a) (vtxM K b) + B' * l +
        ((1 / 2) * (∫ ψ in a..b, (η ψ ^ 2 - deriv η ψ ^ 2)) +
          (1 / 2) * (η b * ⟪Q', v b⟫ - η a * ⟪P', v a⟫)) * l ^ 2 := funext hpoly
  change HasDerivAt (fun l => lemma932I a b (fun ψ => h ψ + l * η ψ) (vtxP K a + l • P')
      (vtxM K b + l • Q')) _ 0
  rw [hfun]
  have hpd := (((hasDerivAt_id (0 : ℝ)).const_mul B').const_add
    (lemma932I a b h (vtxP K a) (vtxM K b))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul ((1 / 2) * (∫ ψ in a..b,
      (η ψ ^ 2 - deriv η ψ ^ 2)) + (1 / 2) * (η b * ⟪Q', v b⟫ - η a * ⟪P', v a⟫)))
  refine hpd.congr_deriv ?_
  simp only [id, mul_one, Nat.cast_ofNat]
  -- identify `B'` with the measure form
  have hIoc : ∫ ψ in Ioc a b, η ψ ∂(sigmaK K) =
      η b * edgeMax K b - η a * edgeMax K a +
        ∫ ψ in a..b, (η ψ * h ψ - (edgeMax L ψ - edgeMax K ψ) * edgeMax K ψ) := by
    have e1 := integral_Ioc_supportFn_sigmaK hL hLne hK hKne hab.le
    have e2 := integral_Ioc_supportFn_sigmaK hK hKne hK hKne hab.le
    have j1 := integrableOn_supportFn_sigmaK' hL hLne K a b
    have j2 := integrableOn_supportFn_sigmaK' hK hKne K a b
    have k1 := Acute.Conc96.intervalIntegrable_volB hL hLne hK hKne a b
    have k2 := Acute.Conc96.intervalIntegrable_volB hK hKne hK hKne a b
    rw [show (fun ψ => η ψ) = fun ψ => supportFn L ψ - supportFn K ψ from rfl,
      integral_sub j1 j2, e1, e2]
    rw [show (fun ψ => η ψ * h ψ - (edgeMax L ψ - edgeMax K ψ) * edgeMax K ψ) =
        fun ψ => (supportFn L ψ * supportFn K ψ - edgeMax L ψ * edgeMax K ψ) -
          (supportFn K ψ * supportFn K ψ - edgeMax K ψ * edgeMax K ψ) by
        funext ψ; simp only [η, h]; ring,
      intervalIntegral.integral_sub k1 k2]
    simp only [η]
    ring
  have hIoo : ∫ ψ in Ioo a b, η ψ ∂(sigmaK K) =
      ∫ ψ in Ioc a b, η ψ ∂(sigmaK K) - η b * edgeLength K b := by
    have hunion : Ioc a b = Ioo a b ∪ {b} := (Ioo_union_right hab).symm
    have hdisj : Disjoint (Ioo a b) {b} := by simp
    have hint : IntegrableOn η (Ioc a b) (sigmaK K) :=
      (integrableOn_supportFn_sigmaK' hL hLne K a b).sub
        (integrableOn_supportFn_sigmaK' hK hKne K a b)
    rw [hunion, setIntegral_union hdisj (measurableSet_singleton b)
      (hint.mono_set Ioo_subset_Ioc_self)
      (hint.mono_set (Set.singleton_subset_iff.2 ⟨hab, le_rfl⟩)), integral_singleton,
      smul_eq_mul, Measure.real, sigmaK_singleton hK hKne,
      ENNReal.toReal_ofReal (edgeLength_nonneg hK hKne b)]
    ring
  have hae : ∫ ψ in a..b, (h ψ * η ψ - deriv h ψ * deriv η ψ) =
      ∫ ψ in a..b, (η ψ * h ψ - (edgeMax L ψ - edgeMax K ψ) * edgeMax K ψ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_deriv_supportFn hK hKne, ae_deriv_supportFn hL hLne,
      lK.ae_differentiableAt, lL.ae_differentiableAt] with ψ d1 d2 g1 g2 _
    have : deriv η ψ = edgeMax L ψ - edgeMax K ψ := by
      simp only [η]
      rw [deriv_fun_sub g2 g1, d1, d2]
    rw [this, show deriv h ψ = edgeMax K ψ from d1]
    ring
  obtain ⟨hPu, hPv⟩ := lemma932_inner_comb (supportFn K a) (edgeMax K a) a
  obtain ⟨hMu, hMv⟩ := lemma932_inner_comb (supportFn K b) (edgeMin K b) b
  have hPu' : ⟪vtxP K a, u a⟫ = h a := hPu
  have hPv' : ⟪vtxP K a, v a⟫ = edgeMax K a := hPv
  have hMu' : ⟪vtxM K b, u b⟫ = h b := hMu
  have hMv' : ⟪vtxM K b, v b⟫ = edgeMin K b := hMv
  simp only [B']
  rw [lemma932_cross_frame (vtxM K b) Q' b, lemma932_cross_frame (vtxP K a) P' a,
    hPu', hPv', hMu', hMv', hP', hQ', hIoo, hIoc, hae, edgeLength]
  simp only [η, h]
  ring

/-- **Lemma 9.3.2, the whole body.** Along a Minkowski segment `K_λ = (1 − λ) K + λ L` of convex
bodies, `d|K_λ|/dλ` at `λ = 0⁺` is `∫_{S¹} ḣ dσ_K`, `ḣ = h_L − h_K` (the circle taken as
`(−π/2, 3π/2]`). -/
theorem lemma932_area_variation {K L : Set ℝ²} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKne : K.Nonempty) (hL : IsCompact L) (hLc : Convex ℝ L) (hLne : L.Nonempty) :
    HasDerivWithinAt (fun l => volume.real (mix l K L))
      (∫ ψ in Ioc (-(π / 2)) (3 * π / 2), (supportFn L ψ - supportFn K ψ) ∂(sigmaK K))
      (Icc 0 1) 0 := by
  rw [← Acute.Conc96.volB_sub_two_mul_volumeReal hK hKc hKne hL hLne]
  have hpoly : HasDerivAt (fun l : ℝ => (1 - l) ^ 2 * volume.real K +
      l * (1 - l) * Acute.Conc96.volB K L + l ^ 2 * volume.real L)
      (Acute.Conc96.volB K L - 2 * volume.real K) 0 := by
    have h1 : HasDerivAt (fun l : ℝ => 1 - l) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have := (((h1.pow 2).mul_const (volume.real K)).add
      (((hasDerivAt_id (0 : ℝ)).mul h1).mul_const (Acute.Conc96.volB K L))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (volume.real L))
    refine this.congr_deriv ?_
    simp
    ring
  refine hpoly.hasDerivWithinAt.congr (fun l hl => ?_) ?_
  · exact Acute.Conc96.volumeReal_mix_expand hK hKc hKne hL hLc hLne hl.1 hl.2
  · exact Acute.Conc96.volumeReal_mix_expand hK hKc hKne hL hLc hLne le_rfl zero_le_one

end AngledSofa.Paper
