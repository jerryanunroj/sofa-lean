import SofaProof.Acute.Lem953Corner

/-!
# Lemma 9.5.3: the lower bound for the core

For `K ∈ K^i_θ` (`0 < θ ≤ π/2`, `0 < φ < θ/2`, `χ = θ − φ`),
`|N(K) ∖ (H̆^R ∪ H̆^L)| ≥ J(W^R_K, q^R) + J(q_K|_I) + J(q^L, Z^L_K)` (`lemma953 : Lemma953`).

Write `q_K = (X, Y)`, `s = sin χ`, `c = cos χ`, `k = s/c`, `d^R = (W^R_K)₁ − X(φ)` and
`d^L = X(χ) − (Z^L_K)₁`. Integration by parts and the cut-line relations
`Y(φ) = k d^R`, `Y(χ) = k d^L` give

  `J(W^R_K, q^R) + J(q_K|_I) + J(q^L, Z^L_K) = k (d^R)²/2 + k (d^L)²/2 + ∫_I Y |X'|`.

The printed proof compares the graph `F` of the core, extended along the downward rays of the
cuts, with `F₀ = min(L, 0)`, and bounds `∫ (F − F₀) ≤ ∫ F⁺`. We carry out the same comparison
directly. Since `X' < 0` on `I` (Section 9.4), the substitution `x = X(t)` and Cavalieri's
principle bound `∫_I Y⁺ |X'|` by the part of the core region over `X(I)`. The two triangles
under the extended rays, of areas `k ((d^R)⁺)²/2` and `k ((d^L)⁺)²/2`, lie over `x > X(φ)` and
`x < X(χ)`. The negative part satisfies `∫_I Y⁻ |X'| ≥ k ((d^R)⁻)²/2 + k ((d^L)⁻)²/2`. This is the
inequality `F ≤ L` of the printed proof: where `X(t)` lies beyond the floor point of a cut, the
core lies below that cut line (Lemma 9.4.5). Lemma 9.4.3 keeps the two triangles disjoint.
-/

noncomputable section

namespace AngledSofa.Acute.Core

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {θ φ : ℝ} {K : Set ℝ²}

/-! ## Triangles -/

theorem integral_tri_right (x0 x1 k : ℝ) :
    ∫ x in x0..x1, k * (x1 - x) = k * (x1 - x0) ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem integral_tri_left (x0 x1 k : ℝ) :
    ∫ x in x0..x1, k * (x - x0) = k * (x1 - x0) ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem lintegral_tri {x0 x1 : ℝ} (h : x0 ≤ x1) (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x ∈ Ioo x0 x1, 0 ≤ f x) :
    ∫⁻ x in Ioo x0 x1, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in x0..x1, f x) := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hf0)

theorem lintegral_tri_right {x0 x1 k : ℝ} (hk : 0 ≤ k) (h : x0 ≤ x1) :
    ∫⁻ x in Ioo x0 x1, ENNReal.ofReal (k * (x1 - x)) =
      ENNReal.ofReal (k * (x1 - x0) ^ 2 / 2) := by
  rw [lintegral_tri h _ (by fun_prop) fun x hx => mul_nonneg hk (by linarith [hx.2]),
    integral_tri_right]

theorem lintegral_tri_left {x0 x1 k : ℝ} (hk : 0 ≤ k) (h : x0 ≤ x1) :
    ∫⁻ x in Ioo x0 x1, ENNReal.ofReal (k * (x - x0)) =
      ENNReal.ofReal (k * (x1 - x0) ^ 2 / 2) := by
  rw [lintegral_tri h _ (by fun_prop) fun x hx => mul_nonneg hk (by linarith [hx.1]),
    integral_tri_left]

/-! ## Slicing the core region -/

/-- Cavalieri's principle over three disjoint ranges of abscissae. -/
theorem lintegral_three_le {A : Set ℝ²} (hA : MeasurableSet A) {B : Set ℝ} {x0 x1 : ℝ}
    (hx : x0 ≤ x1) (hB : B ⊆ Ioo x0 x1) :
    (∫⁻ x in B, volume {y : ℝ | !₂[x, y] ∈ A}) +
        ((∫⁻ x in Ioi x1, volume {y : ℝ | !₂[x, y] ∈ A}) +
          ∫⁻ x in Iio x0, volume {y : ℝ | !₂[x, y] ∈ A}) ≤ volume A := by
  rw [volume_eq_lintegral_slices hA, ← lintegral_union measurableSet_Iio,
    ← lintegral_union (measurableSet_Ioi.union measurableSet_Iio)]
  · exact setLIntegral_le_lintegral _ _
  · rw [Set.disjoint_left]
    intro x hxB hx'
    have := hB hxB
    rcases hx' with h | h
    · exact absurd (mem_Ioi.1 h) (not_lt.2 this.2.le)
    · exact absurd (mem_Iio.1 h) (not_lt.2 this.1.le)
  · rw [Set.disjoint_left]
    intro x h1 h2
    exact absurd ((mem_Iio.1 h2).trans_le hx) (not_lt.2 (mem_Ioi.1 h1).le)

theorem sq_eq_max_sq (d : ℝ) : d ^ 2 = max d 0 ^ 2 + max (-d) 0 ^ 2 := by
  rcases le_total 0 d with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-! ## The abstract comparison -/

/-- The core comparison of Lemma 9.5.3 in coordinates. Here `(X, Y)` is a curve on `[φ, χ]`
with `X' < 0`, `s, c > 0` are `sin χ, cos χ`, the curve lies weakly below the two cut lines
`x s + y c = a − 1` and `−x s + y c = b − 1` and starts and ends on them, and `A` contains
the points below the curve and below the two downward rays of the cuts. -/
theorem core_abstract {A : Set ℝ²} (hA : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    {X Y : ℝ → ℝ} {φ χ s c a b : ℝ} (hφχ : φ < χ) (hs : 0 < s) (hc : 0 < c)
    (hXd : ∀ t ∈ Icc φ χ, HasDerivAt X (deriv X t) t)
    (hYd : ∀ t ∈ Icc φ χ, HasDerivAt Y (deriv Y t) t)
    (hXneg : ∀ t ∈ Ioo φ χ, deriv X t < 0) (hXanti : StrictAntiOn X (Icc φ χ))
    (hXi : IntervalIntegrable (deriv X) volume φ χ)
    (hYi : IntervalIntegrable (deriv Y) volume φ χ)
    (hr1 : X φ * s + Y φ * c = a - 1) (hr2 : -(X χ * s) + Y χ * c = b - 1)
    (hr3 : ∀ t ∈ Icc φ χ, X t * s + Y t * c ≤ a - 1)
    (hr4 : ∀ t ∈ Icc φ χ, -(X t * s) + Y t * c ≤ b - 1) (hab : 2 < a + b)
    (hmc : ∀ t ∈ Ioo φ χ, ∀ y, 0 ≤ y → y < Y t → !₂[X t, y] ∈ A)
    (hmr : ∀ x y, X φ < x → 0 ≤ y → x * s + y * c < a - 1 → !₂[x, y] ∈ A)
    (hml : ∀ x y, x < X χ → 0 ≤ y → -(x * s) + y * c < b - 1 → !₂[x, y] ∈ A) :
    (1 / 2) * ((a - 1) / s * Y φ - 0 * X φ) +
        (1 / 2) * (∫ t in φ..χ, X t * deriv Y t - Y t * deriv X t) +
        (1 / 2) * (X χ * 0 - Y χ * (-(b - 1) / s)) ≤ (volume A).toReal := by
  have hIcc : uIcc φ χ = Icc φ χ := uIcc_of_le hφχ.le
  have hXc : ContinuousOn X (Icc φ χ) := fun t ht => (hXd t ht).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Icc φ χ) := fun t ht => (hYd t ht).continuousAt.continuousWithinAt
  set k := s / c with hk_def
  have hk0 : 0 ≤ k := div_nonneg hs.le hc.le
  have hkc : k * c = s := by rw [hk_def]; field_simp
  set W0 := (a - 1) / s with hW0_def
  set Z0 := -(b - 1) / s with hZ0_def
  have hW0 : W0 * s = a - 1 := by rw [hW0_def]; field_simp
  have hZ0 : Z0 * s = -(b - 1) := by rw [hZ0_def]; field_simp
  have hZW : Z0 < W0 := by
    have : (W0 - Z0) * s > 0 := by nlinarith
    by_contra h; replace h := not_lt.1 h; nlinarith
  have hXlt : X χ < X φ := hXanti ⟨le_rfl, hφχ.le⟩ ⟨hφχ.le, le_rfl⟩ hφχ
  have hφ' : φ ∈ Icc φ χ := ⟨le_rfl, hφχ.le⟩
  have hχ' : χ ∈ Icc φ χ := ⟨hφχ.le, le_rfl⟩
  -- the floor points are in the right order relative to the core endpoints
  have hXχW : X χ ≤ W0 := by
    by_contra h; replace h := not_le.1 h
    have h1 := hr3 χ hχ'
    have h2 : W0 * s < X χ * s := mul_lt_mul_of_pos_right h hs
    have h3 : Y χ * c < 0 := by linarith
    have h4 : Y χ < 0 := by
      by_contra h5; replace h5 := not_lt.1 h5; nlinarith
    have h5 : X χ * s < Z0 * s := by nlinarith
    have h6 := lt_of_mul_lt_mul_right h5 hs.le
    linarith
  have hZXφ : Z0 ≤ X φ := by
    by_contra h; replace h := not_le.1 h
    have h1 := hr4 φ hφ'
    have h2 : X φ * s < Z0 * s := mul_lt_mul_of_pos_right h hs
    have h3 : Y φ * c < 0 := by linarith
    have h4 : Y φ < 0 := by
      by_contra h5; replace h5 := not_lt.1 h5; nlinarith
    have h5 : W0 * s < X φ * s := by nlinarith
    have h6 := lt_of_mul_lt_mul_right h5 hs.le
    linarith
  -- integration by parts
  have hint1 : IntervalIntegrable (fun t => X t * deriv Y t) volume φ χ :=
    hYi.continuousOn_mul (by rw [hIcc]; exact hXc)
  have hint2 : IntervalIntegrable (fun t => Y t * deriv X t) volume φ χ :=
    hXi.continuousOn_mul (by rw [hIcc]; exact hYc)
  have hbp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hXd t (by rwa [hIcc] at ht)) (fun t ht => hYd t (by rwa [hIcc] at ht)) hXi hYi
  have hcomm : ∫ t in φ..χ, deriv X t * Y t = ∫ t in φ..χ, Y t * deriv X t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [intervalIntegral.integral_sub hint1 hint2, hbp, hcomm]
  -- the integral of `Y X'` over `I`
  set f : ℝ → ℝ := fun t => Y t * deriv X t with hf_def
  have hfi : IntegrableOn f (Ioo φ χ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hφχ.le).1 hint2).mono_set
      Ioo_subset_Ioc_self
  have hG : ∫ t in φ..χ, f t =
      (∫⁻ t in Ioo φ χ, ENNReal.ofReal (f t)).toReal -
        (∫⁻ t in Ioo φ χ, ENNReal.ofReal (-f t)).toReal := by
    rw [intervalIntegral.integral_of_le hφχ.le, integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi]
  set Pm := ∫⁻ t in Ioo φ χ, ENNReal.ofReal (f t) with hPm_def
  set Pp := ∫⁻ t in Ioo φ χ, ENNReal.ofReal (-f t) with hPp_def
  have hPm_fin : Pm ≠ ⊤ := hfi.lintegral_lt_top.ne
  have hPp_fin : Pp ≠ ⊤ := hfi.neg.lintegral_lt_top.ne
  -- the substitution `x = X(t)`
  have hd : ∀ t ∈ Ioo φ χ, HasDerivWithinAt X (deriv X t) (Ioo φ χ) t := fun t ht =>
    (hXd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
  have hinj : InjOn X (Ioo φ χ) := hXanti.injOn.mono Ioo_subset_Icc_self
  have himg : X '' Ioo φ χ ⊆ Ioo (X χ) (X φ) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hXanti (Ioo_subset_Icc_self ht) hχ' ht.2,
      hXanti hφ' (Ioo_subset_Icc_self ht) ht.1⟩
  have himg' : Ioo (X χ) (X φ) ⊆ X '' Ioo φ χ := intermediate_value_Ioo' hφχ.le hXc
  -- the upper bound: three disjoint pieces of `A`
  have hcore : Pp ≤ ∫⁻ x in X '' Ioo φ χ, volume {y : ℝ | !₂[x, y] ∈ A} := by
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have e : -f t = |deriv X t| * Y t := by
      rw [hf_def, abs_of_neg (hXneg t ht)]; ring
    rw [e, ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    calc ENNReal.ofReal (Y t) = volume (Ico 0 (Y t)) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ _ := measure_mono fun y hy => hmc t ht y hy.1 hy.2
  have hright : ENNReal.ofReal (k * ((max W0 (X φ)) - X φ) ^ 2 / 2) ≤
      ∫⁻ x in Ioi (X φ), volume {y : ℝ | !₂[x, y] ∈ A} := by
    rw [← lintegral_tri_right hk0 (le_max_right _ _)]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_)
      (lintegral_mono_set Ioo_subset_Ioi_self)
    have hxW : x < W0 := by
      rcases lt_max_iff.1 hx.2 with h | h
      · exact h
      · exact absurd hx.1 (not_lt.2 h.le)
    rw [max_eq_left (hx.1.trans hxW).le]
    calc ENNReal.ofReal (k * (W0 - x)) = volume (Ico 0 (k * (W0 - x))) := by
          rw [Real.volume_Ico, sub_zero]
      _ ≤ _ := measure_mono fun y hy => by
          refine hmr x y hx.1 hy.1 ?_
          have : y * c < k * (W0 - x) * c := mul_lt_mul_of_pos_right hy.2 hc
          have e : k * (W0 - x) * c = W0 * s - x * s := by rw [← hkc]; ring
          linarith
  have hleft : ENNReal.ofReal (k * (X χ - (min Z0 (X χ))) ^ 2 / 2) ≤
      ∫⁻ x in Iio (X χ), volume {y : ℝ | !₂[x, y] ∈ A} := by
    rw [← lintegral_tri_left hk0 (min_le_right _ _)]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_)
      (lintegral_mono_set Ioo_subset_Iio_self)
    have hxZ : Z0 < x := by
      rcases min_lt_iff.1 hx.1 with h | h
      · exact h
      · exact absurd hx.2 (not_lt.2 h.le)
    rw [min_eq_left (hxZ.trans hx.2).le]
    calc ENNReal.ofReal (k * (x - Z0)) = volume (Ico 0 (k * (x - Z0))) := by
          rw [Real.volume_Ico, sub_zero]
      _ ≤ _ := measure_mono fun y hy => by
          refine hml x y hx.2 hy.1 ?_
          have : y * c < k * (x - Z0) * c := mul_lt_mul_of_pos_right hy.2 hc
          have e : k * (x - Z0) * c = x * s - Z0 * s := by rw [← hkc]; ring
          linarith
  have hup := (add_le_add hcore (add_le_add hright hleft)).trans
    (lintegral_three_le hA hXlt.le himg)
  -- the lower bound for the negative part
  set ρ : ℝ → ℝ := fun x => k * (max (x - W0) 0 + max (Z0 - x) 0) with hρ
  have hneg : (∫⁻ x in Ioo (X χ) (max Z0 (X χ)), ENNReal.ofReal (k * ((max Z0 (X χ)) - x))) +
      ∫⁻ x in Ioo (min W0 (X φ)) (X φ), ENNReal.ofReal (k * (x - (min W0 (X φ)))) ≤ Pm := by
    have hsub : Ioo (X χ) (max Z0 (X χ)) ∪ Ioo (min W0 (X φ)) (X φ) ⊆ Ioo (X χ) (X φ) := by
      rintro x (hx | hx)
      · exact ⟨hx.1, hx.2.trans_le (max_le hZXφ hXlt.le)⟩
      · exact ⟨(le_min hXχW hXlt.le).trans_lt hx.1, hx.2⟩
    have hdisj : Disjoint (Ioo (X χ) (max Z0 (X χ))) (Ioo (min W0 (X φ)) (X φ)) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      have : (max Z0 (X χ)) ≤ (min W0 (X φ)) := max_le (le_min hZW.le hZXφ) (le_min hXχW hXlt.le)
      linarith [h1.2, h2.1]
    calc _ ≤ (∫⁻ x in Ioo (X χ) (max Z0 (X χ)), ENNReal.ofReal (ρ x)) +
          ∫⁻ x in Ioo (min W0 (X φ)) (X φ), ENNReal.ofReal (ρ x) := by
          refine add_le_add ?_ ?_
          · refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
            have hxZ : x < Z0 := by
              rcases lt_max_iff.1 hx.2 with h | h
              · exact h
              · exact absurd hx.1 (not_lt.2 h.le)
            rw [max_eq_left (hx.1.trans hxZ).le]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [hρ]
            have := le_max_right (x - W0) 0
            rw [max_eq_left (by linarith : (0 : ℝ) ≤ Z0 - x)]
            nlinarith
          · refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
            have hxW : W0 < x := by
              rcases min_lt_iff.1 hx.1 with h | h
              · exact h
              · exact absurd hx.2 (not_lt.2 h.le)
            rw [min_eq_left (hxW.trans hx.2).le]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [hρ]
            have := le_max_right (Z0 - x) 0
            rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - W0)]
            nlinarith
      _ = ∫⁻ x in Ioo (X χ) (max Z0 (X χ)) ∪ Ioo (min W0 (X φ)) (X φ), ENNReal.ofReal (ρ x) :=
          (lintegral_union measurableSet_Ioo hdisj).symm
      _ ≤ ∫⁻ x in X '' Ioo φ χ, ENNReal.ofReal (ρ x) :=
          lintegral_mono_set (hsub.trans himg')
      _ = ∫⁻ t in Ioo φ χ, ENNReal.ofReal |deriv X t| * ENNReal.ofReal (ρ (X t)) :=
          lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj _
      _ ≤ Pm := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          have e : f t = |deriv X t| * -Y t := by
            rw [hf_def, abs_of_neg (hXneg t ht)]; ring
          rw [e, ENNReal.ofReal_mul (abs_nonneg _)]
          refine mul_le_mul' le_rfl ?_
          rw [ENNReal.ofReal_le_ofReal_iff']
          have h3 := hr3 t (Ioo_subset_Icc_self ht)
          have h4 := hr4 t (Ioo_subset_Icc_self ht)
          simp only [hρ]
          rcases lt_or_ge W0 (X t) with hW | hW
          · left
            rw [max_eq_left (by linarith : (0 : ℝ) ≤ X t - W0),
              max_eq_right (by linarith : Z0 - X t ≤ 0)]
            have e2 : (k * (X t - W0 + 0) + Y t) * c = X t * s - W0 * s + Y t * c := by
              rw [← hkc]; ring
            by_contra hcon; replace hcon := not_le.1 hcon
            have := mul_pos (by linarith : 0 < k * (X t - W0 + 0) + Y t) hc
            linarith
          · rcases lt_or_ge (X t) Z0 with hZ | hZ
            · left
              rw [max_eq_right (by linarith : X t - W0 ≤ 0),
                max_eq_left (by linarith : (0 : ℝ) ≤ Z0 - X t)]
              have e2 : (k * (0 + (Z0 - X t)) + Y t) * c = Z0 * s - X t * s + Y t * c := by
                rw [← hkc]; ring
              by_contra hcon; replace hcon := not_le.1 hcon
              have := mul_pos (by linarith : 0 < k * (0 + (Z0 - X t)) + Y t) hc
              linarith
            · right
              rw [max_eq_right (by linarith : X t - W0 ≤ 0),
                max_eq_right (by linarith : Z0 - X t ≤ 0)]
              simp
  rw [lintegral_tri_right hk0 (le_max_right _ _), lintegral_tri_left hk0 (min_le_right _ _)]
    at hneg
  -- conversion to real numbers
  have hR1 : ((max W0 (X φ)) - X φ) ^ 2 = max (W0 - X φ) 0 ^ 2 := by
    rcases le_total W0 (X φ) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hL1 : (X χ - (min Z0 (X χ))) ^ 2 = max (X χ - Z0) 0 ^ 2 := by
    rcases le_total Z0 (X χ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hL2 : ((max Z0 (X χ)) - X χ) ^ 2 = max (-(X χ - Z0)) 0 ^ 2 := by
    rcases le_total Z0 (X χ) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hR2 : (X φ - (min W0 (X φ))) ^ 2 = max (-(W0 - X φ)) 0 ^ 2 := by
    rcases le_total W0 (X φ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  rw [hR1, hL1] at hup
  rw [hL2, hR2] at hneg
  have hup' := ENNReal.toReal_mono hAfin hup
  rw [ENNReal.toReal_add hPp_fin (by simp), ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hup'
  have hneg' := ENNReal.toReal_mono hPm_fin hneg
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hneg'
  -- the cut-line relations `Y(φ) = k d^R`, `Y(χ) = k d^L`
  have hYφ : Y φ = k * (W0 - X φ) := by
    have : (Y φ - k * (W0 - X φ)) * c = 0 := by
      have e : k * (W0 - X φ) * c = W0 * s - X φ * s := by rw [← hkc]; ring
      linear_combination hr1 - hW0 - e
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hc.ne'
  have hYχ : Y χ = k * (X χ - Z0) := by
    have : (Y χ - k * (X χ - Z0)) * c = 0 := by
      have e : k * (X χ - Z0) * c = X χ * s - Z0 * s := by rw [← hkc]; ring
      linear_combination hr2 + hZ0 - e
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hc.ne'
  have sR := sq_eq_max_sq (W0 - X φ)
  have sL := sq_eq_max_sq (X χ - Z0)
  have kR : k * (W0 - X φ) ^ 2 = k * max (W0 - X φ) 0 ^ 2 + k * max (-(W0 - X φ)) 0 ^ 2 := by
    rw [sR]; ring
  have kL : k * (X χ - Z0) ^ 2 = k * max (X χ - Z0) 0 ^ 2 + k * max (-(X χ - Z0)) 0 ^ 2 := by
    rw [sL]; ring
  rw [hG] at *
  have e1 : (1 / 2) * (W0 * Y φ - 0 * X φ) +
      (1 / 2) * (X χ * Y χ - X φ * Y φ - (Pm.toReal - Pp.toReal) - (Pm.toReal - Pp.toReal)) +
      (1 / 2) * (X χ * 0 - Y χ * Z0) =
      k * (W0 - X φ) ^ 2 / 2 + k * (X χ - Z0) ^ 2 / 2 + Pp.toReal - Pm.toReal := by
    rw [hYφ, hYχ]; ring
  rw [e1]
  linarith

/-! ## Lemma 9.5.3 -/

/-- **Lemma 9.5.3** (lower bound for the core): for `K ∈ K^i_θ`,
`|N(K) ∖ (H̆^R ∪ H̆^L)| ≥ J(W^R_K, q^R) + J(q_K|_I) + J(q^L, Z^L_K)`. -/
theorem lemma953 : Lemma953 := by
  intro θ φ K hθ0 hθ1 hφ0 hφ1 hKi
  have hK := hKi.isCap
  have hI := hKi.inj
  have hpi := pi_pos
  have hφχ : φ < θ - φ := by linarith
  have hsub : Icc φ (θ - φ) ⊆ Ioo 0 θ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs0 := sin_ne hθ0 hθ1
  have hc0 := one_add_cos_ne hθ0 hθ1
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcχ : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd : ∀ i : Fin 2, ∀ t ∈ Icc φ (θ - φ),
      HasDerivAt (fun s => innerC θ K s i) (deriv (fun s => innerC θ K s i) t) t := by
    intro i t ht
    have h := hasDerivAt_innerC_coord hθ0 hθ1 hK hI (hsub ht) i
    rw [h.deriv]; exact h
  have hr1 : innerC θ K φ 0 * sin (θ - φ) + innerC θ K φ 1 * cos (θ - φ) =
      supportFn K (al θ φ) - 1 := by
    have := inner_innerC_u_al hs0 hc0 K φ
    rwa [inner_u_al] at this
  have hr2 : -(innerC θ K (θ - φ) 0 * sin (θ - φ)) + innerC θ K (θ - φ) 1 * cos (θ - φ) =
      supportFn K (be (θ - φ)) - 1 := by
    have := inner_innerC_u_be hs0 hc0 K (θ - φ)
    rwa [inner_u_be] at this
  have hr3 : ∀ t ∈ Icc φ (θ - φ), innerC θ K t 0 * sin (θ - φ) + innerC θ K t 1 * cos (θ - φ) ≤
      supportFn K (al θ φ) - 1 := fun t ht => by
    have := core_le_right hθ0 hθ1 hK hI hφ0 (by linarith) ⟨ht.1, by linarith [ht.2]⟩
    rwa [inner_u_al] at this
  have hr4 : ∀ t ∈ Icc φ (θ - φ),
      -(innerC θ K t 0 * sin (θ - φ)) + innerC θ K t 1 * cos (θ - φ) ≤
        supportFn K (be (θ - φ)) - 1 := fun t ht => by
    have := core_le_left hθ0 hθ1 hK hI hφ0 (by linarith) ⟨by linarith [ht.1], ht.2⟩
    rwa [inner_u_be] at this
  have hab : 2 < supportFn K (al θ φ) + supportFn K (be (θ - φ)) := by
    have := hKi.width
    unfold WidthCond at this
    linarith
  have hfin : volume (coreSet θ φ K) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_nicheθ_lt_top' hθ0 hθ1 hK).ne (measure_mono sdiff_subset)
  have key := core_abstract (measurableSet_coreSet θ φ K) hfin
    (X := fun t => innerC θ K t 0) (Y := fun t => innerC θ K t 1) hφχ hsχ hcχ (hd 0) (hd 1)
    (fun t ht => deriv_X_neg hθ0 hθ1 hK hI (hsub (Ioo_subset_Icc_self ht)))
    ((strictAntiOn_X hθ0 hθ1 hK hI).mono (hsub.trans Ioo_subset_Icc_self))
    (ac_innerC_coord' hθ0 hθ1 hK 0 φ (θ - φ)).intervalIntegrable_deriv
    (ac_innerC_coord' hθ0 hθ1 hK 1 φ (θ - φ)).intervalIntegrable_deriv hr1 hr2 hr3 hr4 hab
    (fun t ht y hy0 hy => mem_core hθ0 hθ1 hφ0 hφ1 hK hI ht hy0 hy)
    (fun x y hx hy0 hy => mem_right hθ0 hθ1 hφ0 hφ1 hK hI hx hy0 hy)
    (fun x y hx hy0 hy => mem_left hθ0 hθ1 hφ0 hφ1 hK hI hx hy0 hy)
  have hJ : curveJ (innerC θ K) φ (θ - φ) = (1 / 2) * ∫ t in φ..(θ - φ),
      (innerC θ K t 0 * deriv (fun s => innerC θ K s 1) t -
        innerC θ K t 1 * deriv (fun s => innerC θ K s 0) t) := by
    unfold curveJ
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hφχ.le] at ht
    simp only [cross]
    rw [(hasDerivAt_innerC_coord hθ0 hθ1 hK hI (hsub ht) 0).deriv,
      (hasDerivAt_innerC_coord hθ0 hθ1 hK hI (hsub ht) 1).deriv]
  rw [hJ]
  simp only [segJ, cross, WR, ZL, vec_coord_zero, vec_coord_one]
  exact key

end AngledSofa.Acute.Core
