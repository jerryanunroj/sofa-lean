import SofaProof.Acute.Setup

/-!
# Lemma A.4.2: concavity of the width margin

**Lemma A.4.2** (Concavity of the width margin). For `0 ≤ c < 1`, write `θ = arccos c` and
`s = sin θ`. Then `D(c) = s H(θ) − c − 2` is strictly concave (`lemmaA42`). Here
`H = Acute.hammersleyH` is the area of the θ-Hammersley sofa of Lemma 5.6.1.

The proof follows the paper. Put `z = θ − s c` and `Q = z/s³`, so that `D(c) = sθ + 1/Q − 2`
and `(sθ)″ = −Q` (`hasDerivAt_sA`, `hasDerivAt_sA1`). Substituting `t = c + (1 − c)x` in
`z = 2 ∫_c^1 √(1 − t²) dt` gives `1/Q = (1 + c)/J(p)` with `p = (1 − c)/(1 + c)` and
`J(p) = 2 ∫_0^1 √((1 − x)(1 + p x)) dx` (`z_eq`, `margin_eq_G`). Differentiating under the
integral sign (`hasDerivAt_Jf`, `hasDerivAt_J1`) gives `(1/Q)″ = 4 (1/J)″(p)/(1 + c)³` with
`(1/J)″ = (2 J′² − J J″)/J³`.

The last step differs from the printed one only in how the moments are bounded. Instead of
the probabilistic averages ⟨T⟩, ⟨T²⟩ and Cauchy–Schwarz, we bound `J`, `J′`, `J″` directly by
polynomial integrals, using `(1 − x)(1 + x/2) ≤ √(1 − x) ≤ 1 − x/2` and
`1 ≤ √(1 + p x) ≤ 1 + x/2` for `0 ≤ p ≤ 1`: `7/6 ≤ J ≤ 11/6`, `0 ≤ J′ ≤ 1/3` and
`−5/48 ≤ J″ ≤ 0` (`Jf_ge`, `Jf_le`, `J1_le`, `J2_ge`). These give
`4(2 J′² − J J″) < J⁴ ≤ J⁴ (1 + c)²`, which is `(1/Q)″ < Q` (`G2_neg`).
-/

noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral

namespace AngledSofa.Paper.LA42

/-- `J(p) = 2 ∫₀¹ √((1 − x)(1 + p x)) dx`, written with the two square roots separated. -/
def Jf (p : ℝ) : ℝ := 2 * ∫ x in (0 : ℝ)..1, √(1 - x) * √(1 + p * x)

/-- `J′(p) = ∫₀¹ x √(1 − x) / √(1 + p x) dx`. -/
def J1 (p : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * √(1 - x) / √(1 + p * x)

/-- `J″(p) = −½ ∫₀¹ x² √(1 − x) / (1 + p x)^{3/2} dx`. -/
def J2 (p : ℝ) : ℝ := -(1 / 2) * ∫ x in (0 : ℝ)..1, x ^ 2 * √(1 - x) / ((1 + p * x) * √(1 + p * x))

lemma pos_of_mem {p x : ℝ} (hp : p ∈ Ioo (-(1 / 2) : ℝ) 2) (hx : x ∈ uIoc (0 : ℝ) 1) :
    1 / 2 < 1 + p * x := by
  rw [uIoc_of_le zero_le_one] at hx
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hp0, hp1⟩ := hp
  rcases le_or_gt 0 p with h | h
  · nlinarith
  · nlinarith

lemma hasDerivAt_sqrt_lin {p x : ℝ} (h : 0 < 1 + p * x) :
    HasDerivAt (fun q => √(1 + q * x)) (x / (2 * √(1 + p * x))) p := by
  have := ((hasDerivAt_id p).mul_const x).const_add 1
  have h2 := this.sqrt h.ne'
  simpa using h2

lemma hasDerivAt_inv_sqrt_lin {p x : ℝ} (h : 0 < 1 + p * x) :
    HasDerivAt (fun q => 1 / √(1 + q * x)) (-(x / (2 * ((1 + p * x) * √(1 + p * x))))) p := by
  have hs : 0 < √(1 + p * x) := sqrt_pos.2 h
  have h1 := (hasDerivAt_sqrt_lin h).inv hs.ne'
  have e : (fun q => 1 / √(1 + q * x)) = (fun q => √(1 + q * x))⁻¹ := by
    ext q; simp
  rw [e]
  refine h1.congr_deriv ?_
  have : √(1 + p * x) ^ 2 = 1 + p * x := sq_sqrt h.le
  rw [this]
  field_simp

theorem hasDerivAt_Jf {p : ℝ} (hp : p ∈ Ioo (-(1 / 2) : ℝ) 2) : HasDerivAt Jf (J1 p) p := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun q x => √(1 - x) * √(1 + q * x))
    (F' := fun q x => √(1 - x) * (x / (2 * √(1 + q * x))))
    (bound := fun _ => 2) (s := Ioo (-(1 / 2) : ℝ) 2) (x₀ := p)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q => (by fun_prop : Continuous fun x => √(1 - x) * √(1 + q * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun x => √(1 - x) * √(1 + p * x)).intervalIntegrable 0 1)
    (by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (ae_of_all _ fun x hx q hq => by
      have h1 := pos_of_mem hq hx
      rw [uIoc_of_le zero_le_one] at hx
      have hs1 : √(1 - x) ≤ 1 := sqrt_le_one.mpr (by linarith [hx.1])
      have hs2 : (1 / 2 : ℝ) ≤ √(1 + q * x) := by
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        exact sqrt_le_sqrt (by linarith)
      have hq0 : 0 < √(1 + q * x) := by linarith
      have hx0 : 0 ≤ x / (2 * √(1 + q * x)) := div_nonneg hx.1.le (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hx0)]
      have : x / (2 * √(1 + q * x)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [hx.2]
      calc √(1 - x) * (x / (2 * √(1 + q * x))) ≤ 1 * 1 :=
            mul_le_mul hs1 this hx0 zero_le_one
        _ ≤ 2 := by norm_num)
    intervalIntegrable_const
    (ae_of_all _ fun x hx q hq => (hasDerivAt_sqrt_lin (by linarith [pos_of_mem hq hx])).const_mul _)
  have h2 := key.2.const_mul 2
  unfold Jf J1
  refine h2.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul (2 : ℝ)]
  congr 1; ext x
  rcases eq_or_ne (√(1 + p * x)) 0 with h | h
  · simp [h]
  · field_simp

lemma half_le_sqrt {q x : ℝ} (h : 1 / 2 < 1 + q * x) : (1 / 2 : ℝ) ≤ √(1 + q * x) := by
  rw [show (1 / 2 : ℝ) = √(1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt (by linarith)

theorem hasDerivAt_J1 {p : ℝ} (hp : p ∈ Ioo (-(1 / 2) : ℝ) 2) : HasDerivAt J1 (J2 p) p := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun q x => x * √(1 - x) * (1 / √(1 + q * x)))
    (F' := fun q x => x * √(1 - x) * (-(x / (2 * ((1 + q * x) * √(1 + q * x))))))
    (bound := fun _ => 2) (s := Ioo (-(1 / 2) : ℝ) 2) (x₀ := p)
    (isOpen_Ioo.mem_nhds hp)
    (Eventually.of_forall fun q => by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (by
      refine (ContinuousOn.intervalIntegrable ?_)
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have h1 : 0 < 1 + p * x := by
        rcases le_or_gt 0 p with h | h
        · nlinarith [hx.1]
        · nlinarith [hx.1, hx.2, hp.1]
      apply ContinuousAt.continuousWithinAt
      have : √(1 + p * x) ≠ 0 := (sqrt_pos.2 h1).ne'
      fun_prop (disch := assumption))
    (by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (ae_of_all _ fun x hx q hq => by
      have h1 := pos_of_mem hq hx
      have hs2 := half_le_sqrt h1
      rw [uIoc_of_le zero_le_one] at hx
      have hs1 : √(1 - x) ≤ 1 := sqrt_le_one.mpr (by linarith [hx.1])
      have hq0 : 0 < √(1 + q * x) := by linarith
      have hd : 1 / 2 ≤ 2 * ((1 + q * x) * √(1 + q * x)) := by nlinarith
      have hx0 : 0 ≤ x / (2 * ((1 + q * x) * √(1 + q * x))) :=
        div_nonneg hx.1.le (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx0,
        abs_of_nonneg (mul_nonneg hx.1.le (sqrt_nonneg _))]
      have : x / (2 * ((1 + q * x) * √(1 + q * x))) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hx.2]
      have hxs : x * √(1 - x) ≤ 1 := by
        calc x * √(1 - x) ≤ 1 * 1 := mul_le_mul hx.2 hs1 (sqrt_nonneg _) zero_le_one
          _ = 1 := by norm_num
      calc x * √(1 - x) * (x / (2 * ((1 + q * x) * √(1 + q * x)))) ≤ 1 * 2 :=
            mul_le_mul hxs this hx0 zero_le_one
        _ ≤ 2 := by norm_num)
    intervalIntegrable_const
    (ae_of_all _ fun x hx q hq =>
      (hasDerivAt_inv_sqrt_lin (by linarith [pos_of_mem hq hx])).const_mul _)
  unfold J1 J2
  have e : (fun q => ∫ x in (0 : ℝ)..1, x * √(1 - x) / √(1 + q * x)) =
      fun q => ∫ x in (0 : ℝ)..1, x * √(1 - x) * (1 / √(1 + q * x)) := by
    ext q; congr 1; ext x; ring
  rw [e]
  refine key.2.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext x
  rw [mul_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-! ## Bounds on `J`, `J′`, `J″` for `0 ≤ p ≤ 1` -/

lemma integral_cubic (a b c d : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2 + d * x ^ 3) = a + b / 2 + c / 3 + d / 4 := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => a * x + b * x ^ 2 / 2 + c * x ^ 3 / 3 +
    d * x ^ 4 / 4)]
  · norm_num
  · intro x _
    have := ((((hasDerivAt_id x).const_mul a).add (((hasDerivAt_pow 2 x).const_mul b).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul c).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul d).div_const 4)
    refine this.congr_deriv ?_
    simp; ring
  · exact (by fun_prop : Continuous fun x : ℝ => a + b * x + c * x ^ 2 + d * x ^ 3).intervalIntegrable _ _

section bounds
variable {p x : ℝ}

lemma sqrt_one_sub_le (hx : x ∈ Icc (0 : ℝ) 1) : √(1 - x) ≤ 1 - x / 2 := by
  rw [Real.sqrt_le_iff]; constructor <;> nlinarith [hx.1, hx.2]

lemma le_sqrt_one_sub (hx : x ∈ Icc (0 : ℝ) 1) : (1 - x) * (1 + x / 2) ≤ √(1 - x) := by
  apply le_sqrt_of_sq_le
  nlinarith [hx.1, hx.2, mul_nonneg hx.1 hx.1, mul_nonneg (mul_nonneg hx.1 hx.1) hx.1,
    mul_nonneg (mul_nonneg (mul_nonneg hx.1 hx.1) hx.1) (sub_nonneg.2 hx.2)]

lemma one_le_sqrt_lin (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ √(1 + p * x) := by
  apply le_sqrt_of_sq_le; nlinarith [mul_nonneg hp.1 hx.1]

lemma sqrt_lin_le (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) : √(1 + p * x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]; constructor
  · linarith [hx.1]
  · nlinarith [mul_le_mul_of_nonneg_right hp.2 hx.1, sq_nonneg x]

lemma cont_J1 (hp : p ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun x => x * √(1 - x) / √(1 + p * x)) (Icc 0 1) := by
  intro x hx
  have : √(1 + p * x) ≠ 0 := by linarith [one_le_sqrt_lin hp hx]
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

lemma cont_J2 (hp : p ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun x => x ^ 2 * √(1 - x) / ((1 + p * x) * √(1 + p * x))) (Icc 0 1) := by
  intro x hx
  have h1 := one_le_sqrt_lin hp hx
  have : (1 + p * x) * √(1 + p * x) ≠ 0 := by
    have : 0 ≤ p * x := mul_nonneg hp.1 hx.1
    positivity
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

theorem Jf_ge (hp : p ∈ Icc (0 : ℝ) 1) : 7 / 6 ≤ Jf p := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((by fun_prop : Continuous fun x : ℝ => 1 + (-1 / 2) * x + (-1 / 2) * x ^ 2 + 0 * x ^ 3).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x => √(1 - x) * √(1 + p * x)).intervalIntegrable 0 1)
    (fun x hx => by
      have := le_sqrt_one_sub hx
      have := one_le_sqrt_lin hp hx
      have h0 : 0 ≤ (1 - x) * (1 + x / 2) := by nlinarith [hx.1, hx.2]
      calc 1 + (-1 / 2) * x + (-1 / 2) * x ^ 2 + 0 * x ^ 3 = (1 - x) * (1 + x / 2) * 1 := by ring
        _ ≤ √(1 - x) * √(1 + p * x) := mul_le_mul (by assumption) (by assumption) zero_le_one
            (sqrt_nonneg _))
  rw [integral_cubic] at h
  unfold Jf; linarith

theorem Jf_le (hp : p ∈ Icc (0 : ℝ) 1) : Jf p ≤ 11 / 6 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((by fun_prop : Continuous fun x => √(1 - x) * √(1 + p * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ => 1 + 0 * x + (-1 / 4) * x ^ 2 + 0 * x ^ 3).intervalIntegrable 0 1)
    (fun x hx => by
      have h1 := sqrt_one_sub_le hx
      have h2 := sqrt_lin_le hp hx
      calc √(1 - x) * √(1 + p * x) ≤ (1 - x / 2) * (1 + x / 2) :=
            mul_le_mul h1 h2 (sqrt_nonneg _) (by linarith [hx.2])
        _ = 1 + 0 * x + (-1 / 4) * x ^ 2 + 0 * x ^ 3 := by ring)
  rw [integral_cubic] at h
  unfold Jf; linarith

theorem J1_nonneg : 0 ≤ J1 p :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hx =>
    div_nonneg (mul_nonneg hx.1 (sqrt_nonneg _)) (sqrt_nonneg _)

theorem J1_le (hp : p ∈ Icc (0 : ℝ) 1) : J1 p ≤ 1 / 3 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((cont_J1 hp).intervalIntegrable_of_Icc zero_le_one)
    ((by fun_prop : Continuous fun x : ℝ => 0 + 1 * x + (-1 / 2) * x ^ 2 + 0 * x ^ 3).intervalIntegrable 0 1)
    (fun x hx => by
      have h1 := sqrt_one_sub_le hx
      have h2 := one_le_sqrt_lin hp hx
      have h3 : 0 ≤ x * √(1 - x) := mul_nonneg hx.1 (sqrt_nonneg _)
      calc x * √(1 - x) / √(1 + p * x) ≤ x * √(1 - x) := div_le_self h3 h2
        _ ≤ x * (1 - x / 2) := mul_le_mul_of_nonneg_left h1 hx.1
        _ = 0 + 1 * x + (-1 / 2) * x ^ 2 + 0 * x ^ 3 := by ring)
  rw [integral_cubic] at h
  unfold J1; linarith

theorem J2_nonpos (hp : p ∈ Icc (0 : ℝ) 1) : J2 p ≤ 0 := by
  have : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ 2 * √(1 - x) / ((1 + p * x) * √(1 + p * x)) :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx => by
      have := mul_nonneg hp.1 hx.1
      positivity
  unfold J2; linarith

theorem J2_ge (hp : p ∈ Icc (0 : ℝ) 1) : -(5 / 48) ≤ J2 p := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((cont_J2 hp).intervalIntegrable_of_Icc zero_le_one)
    ((by fun_prop : Continuous fun x : ℝ => 0 + 0 * x + 1 * x ^ 2 + (-1 / 2) * x ^ 3).intervalIntegrable 0 1)
    (fun x hx => by
      have h1 := sqrt_one_sub_le hx
      have h2 := one_le_sqrt_lin hp hx
      have h0 : 0 ≤ p * x := mul_nonneg hp.1 hx.1
      have h4 : 1 ≤ (1 + p * x) * √(1 + p * x) := by nlinarith
      have h3 : 0 ≤ x ^ 2 * √(1 - x) := by positivity
      calc x ^ 2 * √(1 - x) / ((1 + p * x) * √(1 + p * x)) ≤ x ^ 2 * √(1 - x) := div_le_self h3 h4
        _ ≤ x ^ 2 * (1 - x / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 0 + 0 * x + 1 * x ^ 2 + (-1 / 2) * x ^ 3 := by ring)
  rw [integral_cubic] at h
  unfold J2; linarith

end bounds

/-! ## The circular segment `z = θ − s c` as a rescaled integral -/

lemma hasDerivAt_segAnti {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => (t * √(1 - t ^ 2) - arccos t) / 2) (√(1 - t ^ 2)) t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 h1
  have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub 1)
  have := (((hasDerivAt_id t).mul (hq.sqrt h1.ne')).sub
    (hasDerivAt_arccos ht.1.ne' ht.2.ne)).div_const 2
  refine this.congr_deriv ?_
  have e : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := sq_sqrt h1.le
  field_simp
  simp only [id]
  nlinarith [e]

theorem integral_sqrt_one_sub_sq_from {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    ∫ t in c..1, √(1 - t ^ 2) = (arccos c - c * √(1 - c ^ 2)) / 2 := by
  rw [integral_eq_sub_of_hasDerivAt_of_le hc.2.le (f := fun t => (t * √(1 - t ^ 2) - arccos t) / 2)]
  · simp; ring
  · apply Continuous.continuousOn
    exact ((continuous_id.mul (by fun_prop)).sub continuous_arccos).div_const 2
  · intro t ht
    exact hasDerivAt_segAnti ⟨by linarith [hc.1, ht.1], ht.2⟩
  · exact (by fun_prop : Continuous fun t : ℝ => √(1 - t ^ 2)).intervalIntegrable _ _

/-- The parameter `p = (1 − c)/(1 + c)`. -/
def pc (c : ℝ) : ℝ := (1 - c) / (1 + c)

theorem z_eq {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    arccos c - c * √(1 - c ^ 2) = (1 - c) * √(1 - c) * √(1 + c) * Jf (pc c) := by
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have h1c' : 0 < 1 + c := by linarith [hc.1]
  have hsub := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun t => √(1 - t ^ 2)) h1c.ne' c
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
  rw [integral_sqrt_one_sub_sq_from hc] at hsub
  have hpt : ∀ x ∈ uIcc (0 : ℝ) 1, √(1 - ((1 - c) * x + c) ^ 2) =
      √(1 - c) * √(1 + c) * (√(1 - x) * √(1 + pc c * x)) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have e : 1 - ((1 - c) * x + c) ^ 2 = ((1 - c) * (1 + c)) * ((1 - x) * (1 + pc c * x)) := by
      unfold pc; field_simp; ring
    have hpx : 0 ≤ 1 + pc c * x := by
      have : 0 ≤ pc c := div_nonneg h1c.le h1c'.le
      have := mul_nonneg this hx.1
      linarith
    rw [e, sqrt_mul (mul_nonneg h1c.le h1c'.le), sqrt_mul h1c.le,
      sqrt_mul (by linarith [hx.2])]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul] at hsub
  unfold Jf
  rw [smul_eq_mul] at hsub
  set I := ∫ x in (0 : ℝ)..1, √(1 - x) * √(1 + pc c * x)
  set z := arccos c - c * √(1 - c ^ 2)
  calc z = 2 * (1 - c) * ((1 - c)⁻¹ * (z / 2)) := by field_simp
    _ = 2 * (1 - c) * (√(1 - c) * √(1 + c) * I) := by rw [hsub]
    _ = _ := by ring

/-! ## Derivatives of the margin -/

section deriv
variable {c : ℝ}

lemma pc_mem (hc : c ∈ Ioo (-(1 / 3) : ℝ) 1) : pc c ∈ Ioo (-(1 / 2) : ℝ) 2 := by
  have h1 : 0 < 1 + c := by linarith [hc.1]
  unfold pc
  constructor
  · have : 0 < (1 - c) / (1 + c) := div_pos (by linarith [hc.2]) h1
    linarith
  · rw [div_lt_iff₀ h1]; linarith [hc.1]

lemma pc_mem_Icc (hc : c ∈ Icc (0 : ℝ) 1) : pc c ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 < 1 + c := by linarith [hc.1]
  unfold pc
  exact ⟨div_nonneg (by linarith [hc.2]) h1.le, by rw [div_le_one h1]; linarith [hc.1]⟩

lemma hasDerivAt_pc (hc : c ∈ Ioo (-(1 / 3) : ℝ) 1) :
    HasDerivAt pc (-(2 / (1 + c) ^ 2)) c := by
  have h1 : 1 + c ≠ 0 := by linarith [hc.1]
  have := ((hasDerivAt_id c).const_sub 1).div ((hasDerivAt_id c).const_add 1) h1
  refine this.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The margin with `1/Q` written as `(1 + c)/J(p)`. -/
def G (c : ℝ) : ℝ := √(1 - c ^ 2) * arccos c + (1 + c) / Jf (pc c) - 2

/-- `G′`. -/
def G1 (c : ℝ) : ℝ := -(c * arccos c / √(1 - c ^ 2)) - 1 +
  (1 / Jf (pc c) + 2 * J1 (pc c) / ((1 + c) * Jf (pc c) ^ 2))

/-- `G″`. -/
def G2 (c : ℝ) : ℝ := -((arccos c - c * √(1 - c ^ 2)) / √(1 - c ^ 2) ^ 3) +
  4 * (2 * J1 (pc c) ^ 2 - Jf (pc c) * J2 (pc c)) / ((1 + c) ^ 3 * Jf (pc c) ^ 3)

lemma Ico_sub (hc : c ∈ Ico (0 : ℝ) 1) : c ∈ Ioo (-(1 / 3) : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩

lemma hasDerivAt_sA (hc : c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun c => √(1 - c ^ 2) * arccos c) (-(c * arccos c / √(1 - c ^ 2)) - 1) c := by
  have h1 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hs : 0 < √(1 - c ^ 2) := sqrt_pos.2 h1
  have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * c)) c := by
    simpa using ((hasDerivAt_pow 2 c).const_sub 1)
  have := (hq.sqrt h1.ne').mul (hasDerivAt_arccos hc.1.ne' hc.2.ne)
  refine this.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_sA1 (hc : c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun c => -(c * arccos c / √(1 - c ^ 2)) - 1)
      (-((arccos c - c * √(1 - c ^ 2)) / √(1 - c ^ 2) ^ 3)) c := by
  have h1 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hs : 0 < √(1 - c ^ 2) := sqrt_pos.2 h1
  have e : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt h1.le
  have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * c)) c := by
    simpa using ((hasDerivAt_pow 2 c).const_sub 1)
  have := ((((hasDerivAt_id c).mul (hasDerivAt_arccos hc.1.ne' hc.2.ne)).div (hq.sqrt h1.ne')
    hs.ne').neg).sub_const 1
  refine this.congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp
  linear_combination (-arccos c) * e

lemma hasDerivAt_Jpc (hc : c ∈ Ioo (-(1 / 3) : ℝ) 1) :
    HasDerivAt (fun c => Jf (pc c)) (J1 (pc c) * -(2 / (1 + c) ^ 2)) c :=
  (hasDerivAt_Jf (pc_mem hc)).comp c (hasDerivAt_pc hc)

lemma hasDerivAt_J1pc (hc : c ∈ Ioo (-(1 / 3) : ℝ) 1) :
    HasDerivAt (fun c => J1 (pc c)) (J2 (pc c) * -(2 / (1 + c) ^ 2)) c :=
  (hasDerivAt_J1 (pc_mem hc)).comp c (hasDerivAt_pc hc)

theorem hasDerivAt_G (hc : c ∈ Ico (0 : ℝ) 1) : HasDerivAt G (G1 c) c := by
  have hc' := Ico_sub hc
  have hJ : 0 < Jf (pc c) := by
    linarith [Jf_ge (pc_mem_Icc ⟨hc.1, hc.2.le⟩)]
  have h1 : 0 < 1 + c := by linarith [hc.1]
  have := ((hasDerivAt_sA ⟨by linarith [hc.1], hc.2⟩).add
    (((hasDerivAt_id c).const_add 1).div (hasDerivAt_Jpc hc') hJ.ne')).sub_const 2
  refine this.congr_deriv ?_
  unfold G1
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_G1 (hc : c ∈ Ioo (0 : ℝ) 1) : HasDerivAt G1 (G2 c) c := by
  have hc' : c ∈ Ioo (-(1 / 3) : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  have hJ : 0 < Jf (pc c) := by
    linarith [Jf_ge (pc_mem_Icc ⟨hc.1.le, hc.2.le⟩)]
  have h1 : 0 < 1 + c := by linarith [hc.1]
  have hJ' := hasDerivAt_Jpc hc'
  have hA := hasDerivAt_sA1 ⟨by linarith [hc.1], hc.2⟩
  have hB := (hasDerivAt_const c (1 : ℝ)).div hJ' hJ.ne'
  have hden : HasDerivAt (fun c => (1 + c) * Jf (pc c) ^ 2)
      (1 * Jf (pc c) ^ 2 + (1 + c) * (2 * Jf (pc c) * (J1 (pc c) * -(2 / (1 + c) ^ 2)))) c := by
    have := ((hasDerivAt_id c).const_add 1).mul (hJ'.pow 2)
    refine this.congr_deriv ?_
    simp
  have hC := ((hasDerivAt_J1pc hc').const_mul 2).div hden (by positivity)
  have := hA.add (hB.add hC)
  unfold G1
  refine this.congr_deriv ?_
  unfold G2
  field_simp
  ring

end deriv

/-! ## The sign of the second derivative -/

theorem G2_neg {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) : G2 c < 0 := by
  have hc' : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  have hp := pc_mem_Icc ⟨hc.1.le, hc.2.le⟩
  have hJ0 := Jf_ge hp
  have hJ1 := Jf_le hp
  have hA0 := J1_nonneg (p := pc c)
  have hA1 := J1_le hp
  have hB0 := J2_nonpos hp
  have hB1 := J2_ge hp
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have h1c' : 0 < 1 + c := by linarith [hc.1]
  have hz := z_eq hc'
  have hs : √(1 - c ^ 2) = √(1 - c) * √(1 + c) := by
    rw [← sqrt_mul h1c.le]; ring_nf
  have ha : 0 < √(1 - c) := sqrt_pos.2 h1c
  have hb : 0 < √(1 + c) := sqrt_pos.2 h1c'
  have ea : √(1 - c) ^ 2 = 1 - c := sq_sqrt h1c.le
  have eb : √(1 + c) ^ 2 = 1 + c := sq_sqrt h1c'.le
  have hfirst : (arccos c - c * √(1 - c ^ 2)) / √(1 - c ^ 2) ^ 3 = Jf (pc c) / (1 + c) := by
    rw [hz, hs]
    field_simp
    rw [ea, eb]
  unfold G2
  rw [hfirst]
  set J := Jf (pc c)
  set A := J1 (pc c)
  set B := J2 (pc c)
  have hJ : 0 < J := by linarith
  -- `4(2A² − J B) < J⁴ (1 + c)²`
  have key : 4 * (2 * A ^ 2 - J * B) < J ^ 4 * (1 + c) ^ 2 := by
    have e1 : 4 * (2 * A ^ 2 - J * B) ≤ 4 * (2 * (1 / 3) ^ 2 + (11 / 6) * (5 / 48)) := by
      have : A ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hA0 hA1 2
      have : -(J * B) ≤ (11 / 6) * (5 / 48) := by nlinarith
      linarith
    have e2 : (7 / 6 : ℝ) ^ 4 ≤ J ^ 4 := pow_le_pow_left₀ (by norm_num) hJ0 4
    have e3 : 1 ≤ (1 + c) ^ 2 := by nlinarith [hc.1]
    have e4 : J ^ 4 ≤ J ^ 4 * (1 + c) ^ 2 := le_mul_of_one_le_right (by positivity) e3
    norm_num at e1 e2
    linarith
  rw [neg_add_lt_iff_lt_add, add_zero, div_lt_div_iff₀ (by positivity) h1c']
  nlinarith [key, pow_pos hJ 3, pow_pos h1c' 3]


/-! ## Lemma A.4.2 -/

/-- The width margin `D(c) = s H(θ) − c − 2`, `θ = arccos c`, `s = sin θ`, of Lemma A.4.2. -/
def margin (c : ℝ) : ℝ := sin (arccos c) * Acute.hammersleyH (arccos c) - c - 2

theorem margin_eq_G {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) : margin c = G c := by
  have hc' : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  have hJ : 0 < Jf (pc c) := by linarith [Jf_ge (pc_mem_Icc ⟨hc.1, hc.2.le⟩)]
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have h1c' : 0 < 1 + c := by linarith [hc.1]
  have ha : 0 < √(1 - c) := sqrt_pos.2 h1c
  have hb : 0 < √(1 + c) := sqrt_pos.2 h1c'
  have ea : √(1 - c) ^ 2 = 1 - c := sq_sqrt h1c.le
  have eb : √(1 + c) ^ 2 = 1 + c := sq_sqrt h1c'.le
  have hs : √(1 - c ^ 2) = √(1 - c) * √(1 + c) := by
    rw [← sqrt_mul h1c.le]; ring_nf
  have hz := z_eq hc'
  unfold margin G Acute.hammersleyH
  rw [sin_arccos, cos_arccos hc'.1.le hc'.2.le, mul_comm (√(1 - c ^ 2)) c, hz, hs]
  field_simp
  rw [ea, eb]
  ring

/-- **Lemma A.4.2** (Concavity of the width margin). For `0 ≤ c < 1`, with `θ = arccos c` and
`s = sin θ`, the margin `D(c) = s H(θ) − c − 2` is strictly concave. Here `H` is the area of the
θ-Hammersley sofa, `Acute.hammersleyH θ = θ + cot θ + sin² θ / (θ − sin θ cos θ)` (Lemma 5.6.1). -/
theorem lemmaA42 : StrictConcaveOn ℝ (Ico 0 1)
    (fun c => sin (arccos c) * Acute.hammersleyH (arccos c) - c - 2) := by
  change StrictConcaveOn ℝ (Ico 0 1) margin
  have hint : interior (Ico (0 : ℝ) 1) = Ioo 0 1 := interior_Ico
  have hcont : ContinuousOn margin (Ico 0 1) := by
    have : ContinuousOn G (Ico 0 1) := fun c hc =>
      (hasDerivAt_G hc).continuousAt.continuousWithinAt
    exact this.congr fun c hc => margin_eq_G hc
  have hder : ∀ c ∈ Ioo (0 : ℝ) 1, deriv margin c = G1 c := by
    intro c hc
    have hev : margin =ᶠ[𝓝 c] G := by
      filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
      exact margin_eq_G ⟨hx.1.le, hx.2⟩
    exact ((hasDerivAt_G ⟨hc.1.le, hc.2⟩).congr_of_eventuallyEq hev).deriv
  have hanti : StrictAntiOn G1 (Ioo 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 1) (f' := G2)
      (fun c hc => (hasDerivAt_G1 hc).continuousAt.continuousWithinAt) ?_ ?_
    · intro c hc
      rw [interior_Ioo] at hc ⊢
      exact (hasDerivAt_G1 hc).hasDerivWithinAt
    · intro c hc
      rw [interior_Ioo] at hc
      exact G2_neg hc
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico 0 1) hcont ?_
  rw [hint]
  intro a ha b hb hab
  rw [hder a ha, hder b hb]
  exact hanti ha hb hab

end AngledSofa.Paper.LA42
