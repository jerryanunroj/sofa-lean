import SofaProof.Obtuse.PatternII.Visits
import SofaProof.Obtuse.PatternII.Pairing
import SofaProof.Obtuse.CapI

/-!
# Pattern II: the area bound (Lemmas 17.3.2(a), 17.3.4, 17.4.1 and Theorem 17.4.2, `ξ = 0`)

Throughout, `π/2 < θ < π`, `γ = π − θ`, `K` is a cap of full height, `a, b` are its data and
`q = (q₁, q₂)` its inner corner (written `qII K θ t 0`, `qII K θ t 1`).

## Main results

* `exists_contact`: the supports `a(t), b(t)` are attained on a fixed compact part of `K`
  (proof of Lemma 17.1.3(d)); hence `a, b, q` are Lipschitz on `[0, γ]` (`lip_q0`, `lip_q1`).
* `q1_zero`, `q1_gamma`: `q₂(0) = 1/2`, `q₂(γ) = −1/2` ((17.6)).
* `mem_nicheII_of_lt`: **Lemma 17.3.2(a)** for `ξ = 0`.
* `lem1734c_top`, `lem1734c_bot`, `lem1734d_C`, `lem1734d_A`: **Lemma 17.3.4(c), (d)** for
  `ξ = 0`.
* `up_crossing`: at an up-crossing one of the two contacts has nonnegative offset (proof of
  Theorem 17.4.2).
* `thm1742`: **Theorem 17.4.2** for `ξ = 0` (`Thm1742`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace Crossings

variable {θ : ℝ}

/-! ## Trigonometric facts for `π/2 < θ < π` -/

section Trig

variable (h0 : π / 2 < θ) (h1 : θ < π)
include h0 h1

theorem sinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1

theorem onePlusCos_pos : 0 < 1 + cos θ := one_add_cos_pos (by linarith [pi_pos]) h1

theorem sinS_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : 0 ≤ sin (θ + t) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])

theorem sins_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])

theorem sinS_pos {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) : 0 < sin (θ + t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.1, pi_pos]) (by linarith [ht.2])

theorem sins_pos {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])

/-- `sin(θ + t)` decreases on `[0, γ]`. -/
theorem sinS_lt {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) : sin (θ + t₂) < sin (θ + t₁) := by
  rw [← sin_pi_sub, ← sin_pi_sub (θ + t₁)]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht₂.2]) (by linarith [ht₁.1])
    (by linarith)

/-- `sin t` increases on `[0, γ]`. -/
theorem sins_lt {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) : sin t₁ < sin t₂ :=
  sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht₁.1, pi_pos]) (by linarith [ht₂.2]) h12

theorem sin_sub_pos {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) : 0 < sin (t₂ - t₁) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht₁.1, ht₂.2])

/-- `cos t + cos(γ − t) > 1` on `[0, γ]` ((17.9)). -/
theorem one_lt_cos_sub {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : 1 < cos t - cos (θ + t) := by
  set γ := π - θ
  have hγ0 : 0 < γ := by simp only [γ]; linarith
  have hγ1 : γ < π / 2 := by simp only [γ]; linarith
  have e1 : cos (θ + t) = -cos (γ - t) := by
    rw [← cos_pi_sub]; congr 1; simp only [γ]; ring
  rw [e1, sub_neg_eq_add, cos_add_cos, show (t + (γ - t)) / 2 = γ / 2 by ring]
  have hc2 : 0 < cos (γ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcγ : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hγ1⟩
  have hle : cos (γ / 2) ≤ cos ((t - (γ - t)) / 2) := by
    rw [← cos_abs ((t - (γ - t)) / 2)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hsq : 2 * cos (γ / 2) ^ 2 = 1 + cos γ := by
    rw [cos_sq, show 2 * (γ / 2) = γ by ring]; ring
  nlinarith [mul_le_mul_of_nonneg_left hle hc2.le]

end Trig

/-! ## Coordinates of the inner corner -/

theorem q0_eq (K : Set ℝ²) (θ t : ℝ) :
    qII K θ t 0 = (dataA K θ t * cos t - dataB K t * cos (θ + t)) / sin θ -
      (sin (θ + t) + sin t) / (1 + cos θ) := by
  simp only [qII, yII, wII, v1, v2, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, u_coord_zero, e1_zero, e2_zero]
  ring

theorem q1_eq (K : Set ℝ²) (θ t : ℝ) :
    qII K θ t 1 = (dataA K θ t * sin t - dataB K t * sin (θ + t)) / sin θ +
      (cos (θ + t) + cos t) / (1 + cos θ) := by
  simp only [qII, yII, wII, v1, v2, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, u_coord_one, e1_one, e2_one]
  ring

/-- `e₁ · q = a − 1` in coordinates. -/
theorem q_rel1 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    qII K θ t 0 * sin (θ + t) - qII K θ t 1 * cos (θ + t) = dataA K θ t - 1 := by
  rw [← inner_e1, inner_qII_e1 hs hc]

/-- `e₂ · q = b − 1` in coordinates. -/
theorem q_rel2 (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    qII K θ t 0 * sin t - qII K θ t 1 * cos t = dataB K t - 1 := by
  rw [← inner_e2, inner_qII_e2 hs hc]

/-! ## Truncation and contacts (Lemma 17.1.3(d)) -/

theorem mk_eq (z : ℝ²) : !₂[z 0, z 1] = z := by
  ext i; fin_cases i <;> rfl

/-- The half-strip to the left of `x₀` between the extreme heights lies in a cap of full height,
so moving a point of `K` right to `x₀` keeps it in `K` (proof of Lemma 17.1.3(d)). -/
theorem exists_trunc {K : Set ℝ²} (hK : IsCapII θ K) (hθ : 0 ≤ θ) (hFH : IsFullHeight K) :
    ∃ x₀ : ℝ, ∀ z ∈ K, !₂[max (z 0) x₀, z 1] ∈ K := by
  obtain ⟨⟨zp, hzp, ezp⟩, ⟨zm, hzm, ezm⟩⟩ := hFH
  refine ⟨min (zp 0) (zm 0), fun z hz => ?_⟩
  by_cases hle : min (zp 0) (zm 0) ≤ z 0
  · rw [max_eq_left hle, mk_eq]; exact hz
  rw [not_le] at hle
  rw [max_eq_right hle.le]
  set x₀ := min (zp 0) (zm 0)
  have hP : zp - !₂[zp 0 - x₀, 0] ∈ K :=
    hK.sub_mem hθ hzp (sub_nonneg.2 (min_le_left _ _))
  have hM : zm - !₂[zm 0 - x₀, 0] ∈ K :=
    hK.sub_mem hθ hzm (sub_nonneg.2 (min_le_right _ _))
  obtain ⟨hz1, hz2⟩ := hK.subset hz
  have hl0 : 0 ≤ z 1 + 1 / 2 := by linarith
  have hl1 : 0 ≤ 1 / 2 - z 1 := by linarith
  have := hK.convex hP hM hl0 hl1 (by ring)
  convert this using 1
  ext i; fin_cases i <;> simp [ezp, ezm] <;> ring

theorem bddAbove_x {K : Set ℝ²} (hK : IsCapII θ K) : ∃ M, ∀ z ∈ K, z 0 ≤ M := by
  obtain ⟨M, hM⟩ := hK.bddAbove
  exact ⟨M, fun z hz => hM ⟨z, hz, rfl⟩⟩

/-- The support in a direction with nonnegative first component is attained at a point of `K`
with first coordinate at least `x₀`. -/
theorem exists_contact {K : Set ℝ²} (hK : IsCapII θ K) {x₀ : ℝ}
    (hx₀ : ∀ z ∈ K, !₂[max (z 0) x₀, z 1] ∈ K) {e : ℝ²} (he : 0 ≤ e 0) :
    ∃ A ∈ K, x₀ ≤ A 0 ∧ ⟪A, e⟫ = sSup ((fun z => ⟪z, e⟫) '' K) := by
  obtain ⟨M, hM⟩ := bddAbove_x hK
  set K' := K ∩ {z : ℝ² | x₀ ≤ z 0}
  have hc0 : Continuous fun z : ℝ² => z 0 := by fun_prop
  have hK'c : IsCompact K' := by
    refine IsCompact.of_isClosed_subset (((isCompact_Icc (a := x₀) (b := M)).prod
      (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).image
      (f := fun p : ℝ × ℝ => !₂[p.1, p.2]) (by fun_prop))
      (hK.isClosed.inter (isClosed_le continuous_const hc0)) ?_
    rintro z ⟨hz, hz0⟩
    refine ⟨(z 0, z 1), ⟨⟨hz0, hM z hz⟩, (hK.subset hz).1, (hK.subset hz).2⟩, mk_eq z⟩
  obtain ⟨z₀, hz₀⟩ := hK.nonempty
  have hne : K'.Nonempty := ⟨_, hx₀ z₀ hz₀, by simp⟩
  obtain ⟨A, ⟨hA, hA0⟩, hmax⟩ := hK'c.exists_isMaxOn hne
    (f := fun z => ⟪z, e⟫) (by fun_prop)
  refine ⟨A, hA, hA0, (IsGreatest.csSup_eq (s := (fun z => ⟪z, e⟫) '' K)
    ⟨⟨A, hA, rfl⟩, ?_⟩).symm⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : !₂[max (z 0) x₀, z 1] ∈ K' := ⟨hx₀ z hz, by simp⟩
  have h1 : ⟪z, e⟫ ≤ ⟪!₂[max (z 0) x₀, z 1], e⟫ := by
    rw [inner_eq, inner_eq]
    simp
    nlinarith [le_max_left (z 0) x₀]
  exact h1.trans (hmax hz')

/-! ## Lipschitz bounds -/

theorem abs_comb_sub_le (A0 A1 s s' c c' d : ℝ) (hs : |s - s'| ≤ d) (hc : |c - c'| ≤ d) :
    |(A0 * s - A1 * c) - (A0 * s' - A1 * c')| ≤ (|A0| + |A1|) * d := by
  have : (A0 * s - A1 * c) - (A0 * s' - A1 * c') = A0 * (s - s') - A1 * (c - c') := by ring
  rw [this]
  calc _ ≤ |A0 * (s - s')| + |A1 * (c - c')| := abs_sub _ _
    _ = |A0| * |s - s'| + |A1| * |c - c'| := by rw [abs_mul, abs_mul]
    _ ≤ |A0| * d + |A1| * d := by gcongr
    _ = _ := by ring

theorem abs_mul_sub_le {f f' g g' R d : ℝ} (hf : |f| ≤ R) (hg' : |g'| ≤ 1)
    (hff : |f - f'| ≤ R * d) (hgg : |g - g'| ≤ d) : |f * g - f' * g'| ≤ 2 * R * d := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hf
  have : f * g - f' * g' = f * (g - g') + g' * (f - f') := by ring
  rw [this]
  calc _ ≤ |f * (g - g')| + |g' * (f - f')| := abs_add_le _ _
    _ = |f| * |g - g'| + |g'| * |f - f'| := by rw [abs_mul, abs_mul]
    _ ≤ R * d + 1 * (R * d) := by
        gcongr
    _ = _ := by ring

section Data

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
include h0 h1 hK hFH

/-- The contact of wall 1 (Lemma 17.1.3(d)). -/
theorem exists_contactA (x₀ : ℝ) (hx₀ : ∀ z ∈ K, !₂[max (z 0) x₀, z 1] ∈ K) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : ∃ A ∈ K, x₀ ≤ A 0 ∧ ⟪A, e1 θ t⟫ = dataA K θ t := by
  obtain ⟨A, hA, hA0, he⟩ := exists_contact hK hx₀ (e := e1 θ t)
    (by rw [e1_zero]; exact sinS_nonneg h0 h1 ht)
  exact ⟨A, hA, hA0, he⟩

/-- The contact of wall 2 (Lemma 17.1.3(d)). -/
theorem exists_contactC (x₀ : ℝ) (hx₀ : ∀ z ∈ K, !₂[max (z 0) x₀, z 1] ∈ K) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : ∃ C ∈ K, x₀ ≤ C 0 ∧ ⟪C, e2 t⟫ = dataB K t := by
  obtain ⟨C, hC, hC0, he⟩ := exists_contact hK hx₀ (e := e2 t)
    (by rw [e2_zero]; exact sins_nonneg h0 h1 ht)
  exact ⟨C, hC, hC0, he⟩

/-- The data are bounded and Lipschitz on `[0, γ]` (Lemma 17.1.3(d)). -/
theorem data_bounds : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 (π - θ), ∀ t' ∈ Icc 0 (π - θ),
    |dataA K θ t| ≤ R ∧ |dataB K t| ≤ R ∧ |dataA K θ t - dataA K θ t'| ≤ R * |t - t'| ∧
      |dataB K t - dataB K t'| ≤ R * |t - t'| := by
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨M, hM⟩ := bddAbove_x hK
  set R := |x₀| + |M| + 1
  have hbox : ∀ z ∈ K, x₀ ≤ z 0 → |z 0| + |z 1| ≤ R := fun z hz hz0 => by
    have h1' : |z 1| ≤ 1 / 2 := abs_le.2 ⟨(hK.subset hz).1, (hK.subset hz).2⟩
    have h0' : |z 0| ≤ |x₀| + |M| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le x₀, abs_nonneg M]
      · linarith [le_abs_self M, abs_nonneg x₀, hM z hz]
    linarith
  have hR : 0 ≤ R := by positivity
  have hsin : ∀ t t' : ℝ, |sin (θ + t) - sin (θ + t')| ≤ |t - t'| := fun t t' => by
    have := abs_sin_sub_sin_le (θ + t) (θ + t'); rwa [show θ + t - (θ + t') = t - t' by ring] at this
  have hcos : ∀ t t' : ℝ, |cos (θ + t) - cos (θ + t')| ≤ |t - t'| := fun t t' => by
    have := abs_cos_sub_cos_le (θ + t) (θ + t'); rwa [show θ + t - (θ + t') = t - t' by ring] at this
  -- one-sided bounds
  have hA1 : ∀ t ∈ Icc 0 (π - θ), ∀ t' ∈ Icc 0 (π - θ),
      dataA K θ t - dataA K θ t' ≤ R * |t - t'| := fun t ht t' ht' => by
    obtain ⟨A, hA, hA0, he⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht
    have hle := le_dataA (hK.bdd ht').1 hA
    rw [← he]
    have := abs_comb_sub_le (A 0) (A 1) _ _ _ _ _ (hsin t t') (hcos t t')
    rw [inner_e1] at hle ⊢
    have := (le_abs_self _).trans this
    nlinarith [hbox A hA hA0, abs_nonneg (t - t')]
  have hB1 : ∀ t ∈ Icc 0 (π - θ), ∀ t' ∈ Icc 0 (π - θ),
      dataB K t - dataB K t' ≤ R * |t - t'| := fun t ht t' ht' => by
    obtain ⟨C, hC, hC0, he⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht
    have hle := le_dataB (hK.bdd ht').2 hC
    rw [← he]
    have := abs_comb_sub_le (C 0) (C 1) _ _ _ _ _ (abs_sin_sub_sin_le t t')
      (abs_cos_sub_cos_le t t')
    rw [inner_e2] at hle ⊢
    have := (le_abs_self _).trans this
    nlinarith [hbox C hC hC0, abs_nonneg (t - t')]
  refine ⟨R, hR, fun t ht t' ht' => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨A, hA, hA0, he⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht
    rw [← he, inner_e1]
    calc _ ≤ |A 0 * sin (θ + t)| + |A 1 * cos (θ + t)| := abs_sub _ _
      _ = |A 0| * |sin (θ + t)| + |A 1| * |cos (θ + t)| := by rw [abs_mul, abs_mul]
      _ ≤ |A 0| * 1 + |A 1| * 1 := by gcongr <;> simp [abs_sin_le_one, abs_cos_le_one]
      _ ≤ R := by linarith [hbox A hA hA0]
  · obtain ⟨C, hC, hC0, he⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht
    rw [← he, inner_e2]
    calc _ ≤ |C 0 * sin t| + |C 1 * cos t| := abs_sub _ _
      _ = |C 0| * |sin t| + |C 1| * |cos t| := by rw [abs_mul, abs_mul]
      _ ≤ |C 0| * 1 + |C 1| * 1 := by gcongr <;> simp [abs_sin_le_one, abs_cos_le_one]
      _ ≤ R := by linarith [hbox C hC hC0]
  · rw [abs_le]
    constructor
    · have := hA1 t' ht' t ht; rw [abs_sub_comm] at this; linarith
    · exact hA1 t ht t' ht'
  · rw [abs_le]
    constructor
    · have := hB1 t' ht' t ht; rw [abs_sub_comm] at this; linarith
    · exact hB1 t ht t' ht'

/-- `q₂` is Lipschitz on `[0, γ]`. -/
theorem lip_q1 : ∃ L : ℝ≥0, LipschitzOnWith L (fun t => qII K θ t 1) (Icc 0 (π - θ)) := by
  obtain ⟨R, hR, hb⟩ := data_bounds h0 h1 hK hFH
  have hs := sinθ_pos h0 h1
  have hc := onePlusCos_pos h0 h1
  refine ⟨Real.toNNReal (4 * R / sin θ + 2 / (1 + cos θ)),
    LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_⟩
  obtain ⟨ha, hb', hda, hdb⟩ := hb t ht t' ht'
  rw [Real.dist_eq, Real.dist_eq, q1_eq, q1_eq]
  have e1 := abs_mul_sub_le ha (abs_sin_le_one t') hda (abs_sin_sub_sin_le t t')
  have e2 := abs_mul_sub_le hb' (abs_sin_le_one (θ + t')) hdb
    (by have := abs_sin_sub_sin_le (θ + t) (θ + t')
        rwa [show θ + t - (θ + t') = t - t' by ring] at this)
  have e3 : |cos (θ + t) - cos (θ + t')| ≤ |t - t'| := by
    have := abs_cos_sub_cos_le (θ + t) (θ + t'); rwa [show θ + t - (θ + t') = t - t' by ring] at this
  have e4 := abs_cos_sub_cos_le t t'
  have key : (dataA K θ t * sin t - dataB K t * sin (θ + t)) / sin θ +
      (cos (θ + t) + cos t) / (1 + cos θ) - ((dataA K θ t' * sin t' - dataB K t' * sin (θ + t')) /
      sin θ + (cos (θ + t') + cos t') / (1 + cos θ)) =
      ((dataA K θ t * sin t - dataA K θ t' * sin t') -
        (dataB K t * sin (θ + t) - dataB K t' * sin (θ + t'))) / sin θ +
      ((cos (θ + t) - cos (θ + t')) + (cos t - cos t')) / (1 + cos θ) := by
    field_simp; ring
  rw [key, Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ |((dataA K θ t * sin t - dataA K θ t' * sin t') -
        (dataB K t * sin (θ + t) - dataB K t' * sin (θ + t'))) / sin θ| +
        |((cos (θ + t) - cos (θ + t')) + (cos t - cos t')) / (1 + cos θ)| := abs_add_le _ _
    _ ≤ (2 * R * |t - t'| + 2 * R * |t - t'|) / sin θ + (|t - t'| + |t - t'|) / (1 + cos θ) := by
        rw [abs_div, abs_div, abs_of_pos hs, abs_of_pos hc]
        gcongr
        · exact (abs_sub _ _).trans (add_le_add e1 e2)
        · exact (abs_add_le _ _).trans (add_le_add e3 e4)
    _ = _ := by ring

/-- `q₁` is Lipschitz on `[0, γ]`. -/
theorem lip_q0 : ∃ L : ℝ≥0, LipschitzOnWith L (fun t => qII K θ t 0) (Icc 0 (π - θ)) := by
  obtain ⟨R, hR, hb⟩ := data_bounds h0 h1 hK hFH
  have hs := sinθ_pos h0 h1
  have hc := onePlusCos_pos h0 h1
  refine ⟨Real.toNNReal (4 * R / sin θ + 2 / (1 + cos θ)),
    LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_⟩
  obtain ⟨ha, hb', hda, hdb⟩ := hb t ht t' ht'
  rw [Real.dist_eq, Real.dist_eq, q0_eq, q0_eq]
  have e1 := abs_mul_sub_le ha (abs_cos_le_one t') hda (abs_cos_sub_cos_le t t')
  have e2 := abs_mul_sub_le hb' (abs_cos_le_one (θ + t')) hdb
    (by have := abs_cos_sub_cos_le (θ + t) (θ + t')
        rwa [show θ + t - (θ + t') = t - t' by ring] at this)
  have e3 : |sin (θ + t) - sin (θ + t')| ≤ |t - t'| := by
    have := abs_sin_sub_sin_le (θ + t) (θ + t'); rwa [show θ + t - (θ + t') = t - t' by ring] at this
  have e4 := abs_sin_sub_sin_le t t'
  have key : (dataA K θ t * cos t - dataB K t * cos (θ + t)) / sin θ -
      (sin (θ + t) + sin t) / (1 + cos θ) - ((dataA K θ t' * cos t' - dataB K t' * cos (θ + t')) /
      sin θ - (sin (θ + t') + sin t') / (1 + cos θ)) =
      ((dataA K θ t * cos t - dataA K θ t' * cos t') -
        (dataB K t * cos (θ + t) - dataB K t' * cos (θ + t'))) / sin θ -
      ((sin (θ + t) - sin (θ + t')) + (sin t - sin t')) / (1 + cos θ) := by
    field_simp; ring
  rw [key, Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ |((dataA K θ t * cos t - dataA K θ t' * cos t') -
        (dataB K t * cos (θ + t) - dataB K t' * cos (θ + t'))) / sin θ| +
        |((sin (θ + t) - sin (θ + t')) + (sin t - sin t')) / (1 + cos θ)| := abs_sub _ _
    _ ≤ (2 * R * |t - t'| + 2 * R * |t - t'|) / sin θ + (|t - t'| + |t - t'|) / (1 + cos θ) := by
        rw [abs_div, abs_div, abs_of_pos hs, abs_of_pos hc]
        gcongr
        · exact (abs_sub _ _).trans (add_le_add e1 e2)
        · exact (abs_add_le _ _).trans (add_le_add e3 e4)
    _ = _ := by ring

/-- `b(0) = 1/2`. -/
theorem dataB_zero : dataB K 0 = 1 / 2 := by
  obtain ⟨-, ⟨zm, hzm, ezm⟩⟩ := hFH
  refine IsGreatest.csSup_eq ⟨⟨zm, hzm, ?_⟩, ?_⟩
  · simp [inner_e2, ezm]
  · rintro _ ⟨z, hz, rfl⟩
    simp only [inner_e2, sin_zero, cos_zero]
    linarith [(hK.subset hz).1]

/-- `a(γ) = 1/2`. -/
theorem dataA_gamma : dataA K θ (π - θ) = 1 / 2 := by
  obtain ⟨⟨zp, hzp, ezp⟩, -⟩ := hFH
  refine IsGreatest.csSup_eq ⟨⟨zp, hzp, ?_⟩, ?_⟩
  · simp [inner_e1, ezp, show θ + (π - θ) = π by ring]
  · rintro _ ⟨z, hz, rfl⟩
    simp only [inner_e1, show θ + (π - θ) = π by ring, sin_pi, cos_pi]
    linarith [(hK.subset hz).2]

/-- `q₂(0) = 1/2` ((17.6)). -/
theorem q1_zero : qII K θ 0 1 = 1 / 2 := by
  have hc := (onePlusCos_pos h0 h1).ne'
  have hs := (sinθ_pos h0 h1).ne'
  rw [q1_eq, dataB_zero h0 h1 hK hFH]
  simp only [sin_zero, add_zero, cos_zero, mul_zero, zero_sub]
  field_simp
  ring

/-- `q₂(γ) = −1/2` ((17.6)). -/
theorem q1_gamma : qII K θ (π - θ) 1 = -(1 / 2) := by
  have hc := (onePlusCos_pos h0 h1).ne'
  have hs := (sinθ_pos h0 h1).ne'
  rw [q1_eq, dataA_gamma h0 h1 hK hFH, show θ + (π - θ) = π by ring, sin_pi, cos_pi,
    sin_pi_sub, cos_pi_sub]
  field_simp
  ring

end Data

/-! ## Lemma 17.3.2(a) -/

/-- **Lemma 17.3.2(a)** for `ξ = 0`: a point of `H` at the height of `q(t)`, `0 < t < γ`, and to
its left lies in the niche. -/
theorem mem_nicheII_of_lt (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} {t : ℝ}
    (ht : t ∈ Ioo 0 (π - θ)) {z : ℝ²} (hz : z ∈ Hc) (hz1 : z 1 = qII K θ t 1)
    (hlt : z 0 < qII K θ t 0) : z ∈ nicheII K θ := by
  refine ⟨hz, mem_iUnion₂.2 ⟨t, ht, ?_, ?_⟩⟩
  · rw [inner_e1]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (sinS_pos h0 h1 ht)
  · rw [inner_e2]
    simp only [PiLp.sub_apply, hz1, sub_self, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (sins_pos h0 h1 ht)

/-- Points of `K` lie weakly left of the right boundary `x_K`. -/
theorem le_xK {K : Set ℝ²} (hK : IsCapII θ K) {z : ℝ²} (hz : z ∈ K) : z 0 ≤ xK K (z 1) := by
  obtain ⟨M, hM⟩ := bddAbove_x hK
  refine le_csSup ⟨M, fun x hx => hM _ hx |>.trans_eq' (by simp)⟩ ?_
  simp only [mem_ofPred_eq, mk_eq]
  exact hz

/-! ## Lemma 17.3.4 -/

section Two

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
include h0 h1 hK hFH

/-- The basic comparison of Lemma 17.3.4(a): a contact `A` with wall 1 at `t₂`, tested against
wall 1 at `t₁`. -/
theorem wall1_test {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (hq : qII K θ t₁ 1 = qII K θ t₂ 1) {A : ℝ²} (hA : A ∈ K)
    (hAe : ⟪A, e1 θ t₂⟫ = dataA K θ t₂) :
    sin (θ + t₁) - sin (θ + t₂) + (qII K θ t₂ 0 - qII K θ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) ≤
      (A 1 - qII K θ t₂ 1) * sin (t₂ - t₁) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have k1 := le_dataA (hK.bdd ht₁).1 hA
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K t₁).symm] at k1
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K t₂).symm] at hAe
  have k1' := mul_le_mul_of_nonneg_left k1 (sinS_nonneg h0 h1 ht₂)
  have hσ : sin (t₂ - t₁) = sin (θ + t₂) * cos (θ + t₁) - cos (θ + t₂) * sin (θ + t₁) := by
    rw [← sin_sub]; congr 1; ring
  have k2 : sin (θ + t₁) * (A 0 * sin (θ + t₂) - A 1 * cos (θ + t₂)) =
      sin (θ + t₁) * (qII K θ t₂ 0 * sin (θ + t₂) - qII K θ t₂ 1 * cos (θ + t₂) + 1) := by
    rw [hAe]
  rw [hq] at k1'
  rw [hσ]
  nlinarith [k1', k2]

/-- The basic comparison of Lemma 17.3.4(b): a contact `C` with wall 2 at `t₁`, tested against
wall 2 at `t₂`. -/
theorem wall2_test {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (hq : qII K θ t₁ 1 = qII K θ t₂ 1) {C : ℝ²} (hC : C ∈ K)
    (hCe : ⟪C, e2 t₁⟫ = dataB K t₁) :
    (C 1 - qII K θ t₁ 1) * sin (t₂ - t₁) + (qII K θ t₁ 0 - qII K θ t₂ 0) * sin t₁ * sin t₂ ≤
      sin t₁ - sin t₂ := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have k1 := le_dataB (hK.bdd ht₂).2 hC
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K t₂).symm] at k1
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K t₁).symm] at hCe
  have k1' := mul_le_mul_of_nonneg_left k1 (sins_nonneg h0 h1 ht₁)
  have hσ : sin (t₂ - t₁) = sin t₂ * cos t₁ - cos t₂ * sin t₁ := sin_sub _ _
  have k2 : sin t₂ * (C 0 * sin t₁ - C 1 * cos t₁) =
      sin t₂ * (qII K θ t₁ 0 * sin t₁ - qII K θ t₁ 1 * cos t₁ + 1) := by
    rw [hCe]
  rw [← hq] at k1'
  rw [hσ]
  nlinarith [k1', k2]

/-- **Lemma 17.3.4(c)**, first part (`ξ = 0`): two visits at a height `h ≥ 1/2` have
`x₂ ≤ x₁`. -/
theorem lem1734c_top {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qII K θ t₁ 1 = qII K θ t₂ 1) (hh : 1 / 2 ≤ qII K θ t₂ 1) :
    qII K θ t₂ 0 ≤ qII K θ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have key := wall1_test h0 h1 hK hFH ht₁ ht₂ hq hA hAe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have hS := sinS_lt h0 h1 ht₁ ht₂ h12
  have hX' : 0 ≤ (qII K θ t₂ 0 - qII K θ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sinS_nonneg h0 h1 ht₁)) (sinS_nonneg h0 h1 ht₂)
  have : (A 1 - qII K θ t₂ 1) * sin (t₂ - t₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  linarith

/-- **Lemma 17.3.4(c)**, second part (`ξ = 0`): two visits at a height `h ≤ −1/2` have
`x₁ ≤ x₂`. -/
theorem lem1734c_bot {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qII K θ t₁ 1 = qII K θ t₂ 1) (hh : qII K θ t₁ 1 ≤ -(1 / 2)) :
    qII K θ t₁ 0 ≤ qII K θ t₂ 0 := by
  by_contra hX
  rw [not_le] at hX
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht₁
  have key := wall2_test h0 h1 hK hFH ht₁ ht₂ hq hC hCe
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have hs := sins_lt h0 h1 ht₁ ht₂ h12
  have hX' : 0 ≤ (qII K θ t₁ 0 - qII K θ t₂ 0) * sin t₁ * sin t₂ :=
    mul_nonneg (mul_nonneg (by linarith) (sins_nonneg h0 h1 ht₁)) (sins_nonneg h0 h1 ht₂)
  have : 0 ≤ (C 1 - qII K θ t₁ 1) * sin (t₂ - t₁) := mul_nonneg (by linarith) hσ.le
  linarith

/-- **Lemma 17.3.4(d)**, first part (`ξ = 0`): if `K` has a point on wall 2 at time `t₁` with
offset `β ≥ 0` (that is, `v₂(t₁) · (C − q(t₁)) ≤ 0`), then a later visit to the same height
satisfies `x₂ ≤ x₁`. -/
theorem lem1734d_C {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qII K θ t₁ 1 = qII K θ t₂ 1) {C : ℝ²} (hC : C ∈ K)
    (hCe : ⟪C, e2 t₁⟫ = dataB K t₁)
    (hβ : (C 0 - qII K θ t₁ 0) * cos t₁ + (C 1 - qII K θ t₁ 1) * sin t₁ ≤ 0) :
    qII K θ t₂ 0 ≤ qII K θ t₁ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ ht₂
  have m1 := wall1_test h0 h1 hK hFH ht₁ ht₂ hq hA hAe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  -- the height of `C` above the inner corner
  have hCe' := hCe
  rw [inner_e2, sub_eq_iff_eq_add.1 (q_rel2 hs hc K t₁).symm] at hCe'
  have hE : C 1 - qII K θ t₁ 1 = sin t₁ * ((C 0 - qII K θ t₁ 0) * cos t₁ +
      (C 1 - qII K θ t₁ 1) * sin t₁) - cos t₁ := by
    have := sin_sq_add_cos_sq t₁
    linear_combination (-(C 1 - qII K θ t₁ 1)) * this - cos t₁ * hCe'
  have hE' : C 1 - qII K θ t₁ 1 ≤ -cos t₁ := by
    rw [hE]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sins_nonneg h0 h1 ht₁) hβ]
  have hAh : A 1 - qII K θ t₂ 1 ≤ 1 - cos t₁ := by rw [← hq]; linarith
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have m2 := mul_le_mul_of_nonneg_right hAh hσ.le
  have hS2 : sin (θ + t₂) = sin (θ + t₁) * cos (t₂ - t₁) + cos (θ + t₁) * sin (t₂ - t₁) := by
    rw [← sin_add]; congr 1; ring
  have m3 : 0 ≤ sin (θ + t₁) * (1 - cos (t₂ - t₁)) :=
    mul_nonneg (sinS_nonneg h0 h1 ht₁) (by linarith [cos_le_one (t₂ - t₁)])
  have m4 := mul_pos (sub_pos.2 (one_lt_cos_sub h0 h1 ht₁)) hσ
  have hX' : 0 ≤ (qII K θ t₂ 0 - qII K θ t₁ 0) * sin (θ + t₁) * sin (θ + t₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sinS_nonneg h0 h1 ht₁)) (sinS_nonneg h0 h1 ht₂)
  nlinarith

/-- **Lemma 17.3.4(d)**, second part (`ξ = 0`): if `K` has a point on wall 1 at time `t₂` with
offset `α ≥ 0` (that is, `v₁(t₂) · (A − q(t₂)) ≥ 0`), then an earlier visit to the same height
satisfies `x₁ ≤ x₂`. -/
theorem lem1734d_A {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (π - θ)) (ht₂ : t₂ ∈ Icc 0 (π - θ))
    (h12 : t₁ < t₂) (hq : qII K θ t₁ 1 = qII K θ t₂ 1) {A : ℝ²} (hA : A ∈ K)
    (hAe : ⟪A, e1 θ t₂⟫ = dataA K θ t₂)
    (hα : 0 ≤ (A 0 - qII K θ t₂ 0) * cos (θ + t₂) + (A 1 - qII K θ t₂ 1) * sin (θ + t₂)) :
    qII K θ t₁ 0 ≤ qII K θ t₂ 0 := by
  by_contra hX
  rw [not_le] at hX
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ ht₁
  have m1 := wall2_test h0 h1 hK hFH ht₁ ht₂ hq hC hCe
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  have hC1 : -(1 / 2) ≤ C 1 := (hK.subset hC).1
  have hAe' := hAe
  rw [inner_e1, sub_eq_iff_eq_add.1 (q_rel1 hs hc K t₂).symm] at hAe'
  have hD : A 1 - qII K θ t₂ 1 = sin (θ + t₂) * ((A 0 - qII K θ t₂ 0) * cos (θ + t₂) +
      (A 1 - qII K θ t₂ 1) * sin (θ + t₂)) - cos (θ + t₂) := by
    have := sin_sq_add_cos_sq (θ + t₂)
    linear_combination (-(A 1 - qII K θ t₂ 1)) * this - cos (θ + t₂) * hAe'
  have hD' : -cos (θ + t₂) ≤ A 1 - qII K θ t₂ 1 := by
    rw [hD]; nlinarith [mul_nonneg (sinS_nonneg h0 h1 ht₂) hα]
  have hCh : -cos (θ + t₂) - 1 ≤ C 1 - qII K θ t₁ 1 := by rw [hq]; linarith
  have hσ := sin_sub_pos h0 h1 ht₁ ht₂ h12
  have m2 := mul_le_mul_of_nonneg_right hCh hσ.le
  have hs1 : sin t₁ = sin t₂ * cos (t₂ - t₁) - cos t₂ * sin (t₂ - t₁) := by
    rw [← sin_sub]; congr 1; ring
  have m3 : 0 ≤ sin t₂ * (1 - cos (t₂ - t₁)) :=
    mul_nonneg (sins_nonneg h0 h1 ht₂) (by linarith [cos_le_one (t₂ - t₁)])
  have m4 := mul_pos (sub_pos.2 (one_lt_cos_sub h0 h1 ht₂)) hσ
  have hX' : 0 ≤ (qII K θ t₁ 0 - qII K θ t₂ 0) * sin t₁ * sin t₂ :=
    mul_nonneg (mul_nonneg (by linarith) (sins_nonneg h0 h1 ht₁)) (sins_nonneg h0 h1 ht₂)
  nlinarith

/-- At an up-crossing one of the two contacts has nonnegative offset: `s q₂′ = F sin t +
G sin(γ − t)` (proof of Theorem 17.4.2, from (17.8)). -/
theorem up_crossing {t : ℝ} (ht : t ∈ Ioo 0 (π - θ)) {d0 d1 : ℝ}
    (hd0 : HasDerivAt (fun t => qII K θ t 0) d0 t) (hd1 : HasDerivAt (fun t => qII K θ t 1) d1 t)
    (hpos : 0 < d1) :
    (∃ A ∈ K, ⟪A, e1 θ t⟫ = dataA K θ t ∧
      0 ≤ (A 0 - qII K θ t 0) * cos (θ + t) + (A 1 - qII K θ t 1) * sin (θ + t)) ∨
    (∃ C ∈ K, ⟪C, e2 t⟫ = dataB K t ∧
      (C 0 - qII K θ t 0) * cos t + (C 1 - qII K θ t 1) * sin t ≤ 0) := by
  have hs := (sinθ_pos h0 h1).ne'
  have hc := (onePlusCos_pos h0 h1).ne'
  have htI : t ∈ Icc 0 (π - θ) := Ioo_subset_Icc_self ht
  have hnhds : Icc 0 (π - θ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  obtain ⟨x₀, hx₀⟩ := exists_trunc hK (by linarith [pi_pos]) hFH
  obtain ⟨A, hA, -, hAe⟩ := exists_contactA h0 h1 hK hFH x₀ hx₀ htI
  obtain ⟨C, hC, -, hCe⟩ := exists_contactC h0 h1 hK hFH x₀ hx₀ htI
  -- wall 1: `t' ↦ e₁(t') · (q(t') − A)` has a minimum at `t`
  set φ : ℝ → ℝ := fun t' => qII K θ t' 0 * sin (θ + t') - qII K θ t' 1 * cos (θ + t') -
    (A 0 * sin (θ + t') - A 1 * cos (θ + t'))
  have hφmin : IsLocalMin φ t := by
    filter_upwards [hnhds] with t' ht'
    simp only [φ]
    rw [q_rel1 hs hc, q_rel1 hs hc]
    have h1' := le_dataA (hK.bdd ht').1 hA
    rw [inner_e1] at h1' hAe
    linarith
  have hS : HasDerivAt (fun t' => sin (θ + t')) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have hC' : HasDerivAt (fun t' => cos (θ + t')) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have hφd : HasDerivAt φ (d0 * sin (θ + t) + qII K θ t 0 * cos (θ + t) -
      (d1 * cos (θ + t) + qII K θ t 1 * -sin (θ + t)) -
      (A 0 * cos (θ + t) - A 1 * -sin (θ + t))) t :=
    ((hd0.mul hS).sub (hd1.mul hC')).sub ((hS.const_mul (A 0)).sub (hC'.const_mul (A 1)))
  have eφ := hφmin.hasDerivAt_eq_zero hφd
  -- wall 2
  set ψ : ℝ → ℝ := fun t' => qII K θ t' 0 * sin t' - qII K θ t' 1 * cos t' -
    (C 0 * sin t' - C 1 * cos t')
  have hψmin : IsLocalMin ψ t := by
    filter_upwards [hnhds] with t' ht'
    simp only [ψ]
    rw [q_rel2 hs hc, q_rel2 hs hc]
    have h1' := le_dataB (hK.bdd ht').2 hC
    rw [inner_e2] at h1' hCe
    linarith
  have hψd : HasDerivAt ψ (d0 * sin t + qII K θ t 0 * cos t -
      (d1 * cos t + qII K θ t 1 * -sin t) - (C 0 * cos t - C 1 * -sin t)) t :=
    ((hd0.mul (hasDerivAt_sin t)).sub (hd1.mul (hasDerivAt_cos t))).sub
      (((hasDerivAt_sin t).const_mul (C 0)).sub ((hasDerivAt_cos t).const_mul (C 1)))
  have eψ := hψmin.hasDerivAt_eq_zero hψd
  have hθ : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub]; congr 1; ring
  have hsθ := sinθ_pos h0 h1
  have hs1 := sins_pos h0 h1 ht
  have hS1 := sinS_pos h0 h1 ht
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_le] at hcon
  have hα := hcon.1 A hA hAe
  have hβ := hcon.2 C hC hCe
  -- `d₁ sin θ = sin t · α − sin(θ + t) · κ`
  have key : d1 * sin θ = sin t * ((A 0 - qII K θ t 0) * cos (θ + t) +
      (A 1 - qII K θ t 1) * sin (θ + t)) - sin (θ + t) * ((C 0 - qII K θ t 0) * cos t +
      (C 1 - qII K θ t 1) * sin t) := by
    rw [hθ]; linear_combination sin t * eφ - sin (θ + t) * eψ
  nlinarith [mul_pos hpos hsθ, mul_neg_of_pos_of_neg hs1 hα, mul_pos hS1 hβ]

end Two

/-! ## The right boundary `x_K` -/

section XK

variable {K : Set ℝ²} (hK : IsCapII θ K) (hθ : 0 ≤ θ) (hFH : IsFullHeight K)
include hK hθ hFH

/-- The half-strip to the left of `x₀` between the two lines lies in `K`. -/
theorem exists_left : ∃ x₀ : ℝ, ∀ h ∈ Icc (-(1 / 2) : ℝ) (1 / 2), !₂[x₀, h] ∈ K := by
  obtain ⟨⟨zp, hzp, ezp⟩, ⟨zm, hzm, ezm⟩⟩ := hFH
  set x₀ := min (zp 0) (zm 0)
  have hP : zp - !₂[zp 0 - x₀, 0] ∈ K :=
    hK.sub_mem hθ hzp (sub_nonneg.2 (min_le_left _ _))
  have hM : zm - !₂[zm 0 - x₀, 0] ∈ K :=
    hK.sub_mem hθ hzm (sub_nonneg.2 (min_le_right _ _))
  refine ⟨x₀, fun h hh => ?_⟩
  have := hK.convex hP hM (a := h + 1 / 2) (b := 1 / 2 - h) (by linarith [hh.1])
    (by linarith [hh.2]) (by ring)
  convert this using 1
  ext i; fin_cases i <;> simp [ezp, ezm] <;> ring

theorem xK_mem {h : ℝ} (hh : h ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : !₂[xK K h, h] ∈ K := by
  obtain ⟨x₀, hx₀⟩ := exists_left hK hθ hFH
  obtain ⟨M, hM⟩ := bddAbove_x hK
  have hcl : IsClosed {x : ℝ | !₂[x, h] ∈ K} :=
    hK.isClosed.preimage (by fun_prop)
  exact hcl.csSup_mem ⟨x₀, hx₀ h hh⟩ ⟨M, fun x hx => (hM _ hx).trans_eq' (by simp)⟩

theorem xK_bounds : ∃ x₀ M : ℝ, ∀ h ∈ Icc (-(1 / 2) : ℝ) (1 / 2), x₀ ≤ xK K h ∧ xK K h ≤ M := by
  obtain ⟨x₀, hx₀⟩ := exists_left hK hθ hFH
  obtain ⟨M, hM⟩ := bddAbove_x hK
  refine ⟨x₀, M, fun h hh => ⟨?_, ?_⟩⟩
  · have := le_xK hK (hx₀ h hh); simpa using this
  · have := hM _ (xK_mem hK hθ hFH hh); simpa using this

/-- `x_K` is concave on `[−1/2, 1/2]`. -/
theorem concaveOn_xK : ConcaveOn ℝ (Icc (-(1 / 2) : ℝ) (1 / 2)) (xK K) := by
  refine ⟨convex_Icc _ _, fun h hh h' hh' a b ha hb hab => ?_⟩
  have hm := hK.convex (xK_mem hK hθ hFH hh) (xK_mem hK hθ hFH hh') ha hb hab
  have := le_xK hK hm
  simpa [smul_eq_mul] using this

theorem integrableOn_xK : IntegrableOn (xK K) (Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
  obtain ⟨x₀, M, hb⟩ := xK_bounds hK hθ hFH
  have hcont : ContinuousOn (xK K) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    ((concaveOn_xK hK hθ hFH).subset Ioo_subset_Icc_self (convex_Ioo _ _)).continuousOn
      isOpen_Ioo
  refine Integrable.mono' (integrable_const (|x₀| + |M|))
    (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun h hh => ?_))
  obtain ⟨h1, h2⟩ := hb h (Ioo_subset_Icc_self hh)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le x₀, le_abs_self M, abs_nonneg x₀, abs_nonneg M]

end XK

theorem isOpen_WII (θ t : ℝ) (q : ℝ²) : IsOpen (WII θ t q) := by
  have : WII θ t q = {z | ⟪z - q, e1 θ t⟫ < 0} ∩ {z | ⟪z - q, e2 t⟫ < 0} := rfl
  rw [this]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

theorem measurableSet_sdiff_nicheII {K : Set ℝ²} (hK : IsCapII θ K) :
    MeasurableSet (K \ nicheII K θ) := by
  have hH : IsClosed Hc := by
    have : Hc = {z : ℝ² | -(1 / 2) ≤ z 1} ∩ {z : ℝ² | z 1 ≤ 1 / 2} := rfl
    rw [this]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  exact hK.isClosed.measurableSet.diff (hH.measurableSet.inter
    (isOpen_biUnion fun t _ => isOpen_WII θ t _).measurableSet)

/-! ## Theorem 17.4.2 -/

/-- **Theorem 17.4.2** for `ξ = 0`: every cap of full height that satisfies (C) has
`A(K) ≤ Q_II(K)`. The proof follows Lemma 17.4.1 (pairing crossings across the strip), with
condition (i) from (C) and Lemma 17.3.2(a), (ii) from Lemma 17.3.4(d) and (iii) from
Lemma 17.3.4(c); the area formula is `Banach.indicatrix`. -/
theorem thm1742 : Thm1742 := by
  intro θ h0 h1 K hK hFH hC
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hγ : 0 ≤ π - θ := by linarith
  set p : ℝ → ℝ := fun t => qII K θ t 1 with hp
  set x : ℝ → ℝ := fun t => qII K θ t 0 with hx
  obtain ⟨L1, hL1⟩ := lip_q1 h0 h1 hK hFH
  obtain ⟨L0, hL0⟩ := lip_q0 h0 h1 hK hFH
  -- the times where `q₁` is not differentiable form a null set
  set Z := {t | t ∈ Ioo 0 (π - θ) ∧ ¬DifferentiableAt ℝ x t}
  have hZ : volume Z = 0 := by
    have := hL0.ae_differentiableWithinAt_of_mem_real
    rw [ae_iff] at this
    refine measure_mono_null (fun t ht => ?_) this
    intro hw
    exact ht.2 ((hw (Ioo_subset_Icc_self ht.1)).differentiableAt (Icc_mem_nhds ht.1.1 ht.1.2))
  have hxint : IntegrableOn x (Icc 0 (π - θ)) := hL0.continuousOn.integrableOn_Icc
  obtain ⟨hreg, hint, heq⟩ := Banach.indicatrix hL1 hγ hxint hZ
  set σ : ℝ → ℝ := fun h => -∑ᶠ t ∈ crossings p 0 (π - θ) h,
    x t * (SignType.sign (deriv p t) : ℝ) with hσ
  have hp0 : p 0 = 1 / 2 := q1_zero h0 h1 hK hFH
  have hpγ : p (π - θ) = -(1 / 2) := q1_gamma h0 h1 hK hFH
  have hpc : ContinuousOn p (Icc 0 (π - θ)) := hL1.continuousOn
  set S := K \ nicheII K θ
  set f : ℝ → ℝ := fun h => xK K h - σ h with hf
  -- the section bound inside the strip, and `σ ≤ 0` outside it
  have hin : ∀ᵐ h, h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      volume {z : ℝ | !₂[z, h] ∈ S} ≤ ENNReal.ofReal (f h) ∧ 0 ≤ f h := by
    filter_upwards [hreg] with h hh
    obtain ⟨⟨hfin, hreg'⟩, hZ'⟩ := hh
    intro hstrip
    have hR : Pairing.Regular p 0 (π - θ) h := ⟨hpc, hreg'⟩
    -- condition (ii)
    have hii : ∀ u ∈ crossings p 0 (π - θ) h, 0 < deriv p u →
        (∀ c ∈ crossings p 0 (π - θ) h, c < u → x c ≤ x u) ∨
          (∀ c ∈ crossings p 0 (π - θ) h, u < c → x c ≤ x u) := by
      intro u hu hpos
      obtain ⟨huI, hud, -⟩ := hreg' u hu
      have hdx : DifferentiableAt ℝ x u := by
        by_contra hnd; exact hZ' u hu ⟨huI, hnd⟩
      rcases up_crossing h0 h1 hK hFH huI hdx.hasDerivAt hud hpos with
        ⟨A, hA, hAe, hα⟩ | ⟨C, hCK, hCe, hβ⟩
      · exact Or.inl fun c hc hcu => lem1734d_A h0 h1 hK hFH hc.1 hu.1 hcu
          (hc.2.trans hu.2.symm) hA hAe hα
      · exact Or.inr fun c hc huc => lem1734d_C h0 h1 hK hFH hu.1 hc.1 huc
          (hu.2.trans hc.2.symm) hCK hCe hβ
    obtain ⟨c, hc, hσc⟩ := Pairing.pairing_strip hR hfin hγ (by rw [hp0]; exact hstrip.2)
      (by rw [hpγ]; exact hstrip.1) x hii
    have hσc' : σ h ≤ x c := hσc
    have hcI := (hreg' c hc).1
    have hpc' : p c = h := hc.2
    have hqK : qII K θ c ∈ K := hC c hc.1 (by
      show |p c| < 1 / 2
      rw [hpc', abs_lt]; exact ⟨hstrip.1, hstrip.2⟩)
    have hxc : x c ≤ xK K h := by
      have := le_xK hK hqK; rwa [show qII K θ c 1 = h from hpc'] at this
    have hsub : {z : ℝ | !₂[z, h] ∈ S} ⊆ Icc (x c) (xK K h) := by
      intro z hz
      obtain ⟨hzK, hzN⟩ := hz
      refine ⟨?_, by simpa using le_xK hK hzK⟩
      by_contra hlt
      rw [not_le] at hlt
      exact hzN (mem_nicheII_of_lt h0 h1 hcI (hK.subset hzK) (by simpa using hpc'.symm)
        (by simpa using hlt))
    refine ⟨(measure_mono hsub).trans ?_, by simp only [hf]; linarith⟩
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by simp only [hf]; linarith)
  have hout : ∀ᵐ h, h ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → σ h ≤ 0 := by
    filter_upwards [hreg] with h hh
    obtain ⟨⟨hfin, hreg'⟩, -⟩ := hh
    intro hnot
    have hR : Pairing.Regular p 0 (π - θ) h := ⟨hpc, hreg'⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · exact Pairing.pairing_below hR hfin (by rw [hp0]; linarith) (by rw [hpγ]; exact hlo) x
        fun c hc c' hc' hcc' => lem1734c_bot h0 h1 hK hFH hc.1 hc'.1 hcc'
          (hc.2.trans hc'.2.symm) (by rw [show qII K θ c 1 = h from hc.2]; linarith)
    · exact Pairing.pairing_above hR hfin (by rw [hp0]; exact hhi) (by rw [hpγ]; linarith) x
        fun c hc c' hc' hcc' => lem1734c_top h0 h1 hK hFH hc.1 hc'.1 hcc'
          (hc.2.trans hc'.2.symm) (by rw [show qII K θ c' 1 = h from hc'.2]; linarith)
  -- sections outside the open strip are empty or of null height
  have hedge : ∀ᵐ h : ℝ, h ≠ 1 / 2 ∧ h ≠ -(1 / 2) := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (-(1 / 2) : ℝ)]
      with h h1' h2' using ⟨h1', h2'⟩
  have hsec : ∀ᵐ h, volume {z : ℝ | !₂[z, h] ∈ S} ≤
      (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator (fun h => ENNReal.ofReal (f h)) h := by
    filter_upwards [hin, hedge] with h hh he
    by_cases hstrip : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    · rw [indicator_of_mem hstrip]; exact (hh hstrip).1
    · rw [indicator_of_notMem hstrip]
      have : {z : ℝ | !₂[z, h] ∈ S} = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => hstrip ?_
        have := hK.subset hz.1
        simp only [Hc, mem_ofPred_eq] at this
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
        exact ⟨lt_of_le_of_ne this.1 (Ne.symm he.2), lt_of_le_of_ne this.2 he.1⟩
      rw [this, measure_empty]
  -- integrability
  have hσint : Integrable σ := hint.neg
  have hxKint := integrableOn_xK hK hθ0 hFH
  have hfint : IntegrableOn f (Ioo (-(1 / 2) : ℝ) (1 / 2)) := hxKint.sub hσint.integrableOn
  have hfnn : 0 ≤ᵐ[volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))] f :=
    (ae_restrict_iff' measurableSet_Ioo).2 (hin.mono fun h hh hs => (hh hs).2)
  -- the area
  have hA : areaII K θ ≤ ENNReal.ofReal (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) := by
    rw [areaII, volume_eq_lintegral_horizontal (measurableSet_sdiff_nicheII hK),
      ofReal_integral_eq_lintegral_ofReal hfint hfnn, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_mono_ae hsec
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `∫_strip (x_K − σ) ≤ ∫ x_K − ∫ σ = Q_II(K)`
  have hcompl : ∫ h in (Ioo (-(1 / 2) : ℝ) (1 / 2))ᶜ, σ h ≤ 0 := by
    refine setIntegral_nonpos_ae measurableSet_Ioo.compl ?_
    filter_upwards [hout, hedge] with h hh he hnot
    refine hh fun hI => hnot ⟨lt_of_le_of_ne hI.1 (Ne.symm he.2), lt_of_le_of_ne hI.2 he.1⟩
  have hsplit := integral_add_compl (measurableSet_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)) hσint
  have hQ : QII K θ = (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), xK K h) - ∫ h, σ h := by
    rw [QII, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    congr 1
    rw [hσ, integral_neg, neg_neg]
    exact heq
  rw [hQ, hf, integral_sub hxKint hσint.integrableOn]
  linarith

end Crossings

export Crossings (thm1742)

end AngledSofa.Obtuse
