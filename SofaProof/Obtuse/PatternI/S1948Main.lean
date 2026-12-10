import SofaProof.Obtuse.PatternI.S1948Integ
import SofaProof.Obtuse.PatternI.S1948Cap

/-!
# Theorem 19.4.8 (with the overlap condition (O))

This file assembles the proof of **Theorem 19.4.8** in the form `Thm1948O` of
`S1959Defs.lean`, taking Lemma 19.1.1 (`Lem1911`) as a hypothesis.

The proof avoids winding numbers. Write `q = q_K`, `s = sin θ`, and let `a = φ'` and `b = χ'` be
the adapted cuts.

1. `tail_identity`: `|K| − Q_θ = J_Γ + |R_B| + |R_D|`, where
   `J_Γ = J(q|_{[φ,χ]}) + J(q(χ), X_β(χ)) + J(X_α(φ), q(φ))`.
2. The fan formula (`cycJ_fan`) evaluates the closing curves
   `C_α[φ, a]`, `C_β[b, χ]` (to the floor) and `C_α[a, b]`, `C_β[a, b]` (to the height `Y`).
   With the additivity of `J(q|_I)` and the polynomial identity `closing_identity` this gives
   `2 J_Γ = 2 I_{αB} + 2 I_{βD} + I_{αY} + I_{βY} + |A_b| − |A_a| + |B_a| − |B_b| + |T_a| + |T_b|`.
3. The integrated count (`count_integrated`) and the area formula for the fans
   (`volume_lowB`, ..., `volume_penD`) bound the right-hand side by
   `2 |K ∩ N(K)| + s² ∫_φ^θ (F⁻)² + s² ∫_0^χ (G⁻)²`.
4. Splitting the penalty integrals at `m` gives `Q^pen_m + E_end`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Areas as real numbers -/

theorem vr_boxA {t X Y : ℝ} (hs : 0 < sin (θ - t)) (hY : 0 ≤ Y)
    (hX : ∀ y ∈ Icc 0 Y, -X ≤ rA θ K t y ∧ rA θ K t y ≤ X) :
    volume.real (boxS X Y ∩ halfA θ K t) =
      Y * X - Y * ((innerC θ K t 0 - (0 - innerC θ K t 1) * (cos (θ - t) / sin (θ - t))) +
        (innerC θ K t 0 - (Y - innerC θ K t 1) * (cos (θ - t) / sin (θ - t)))) / 2 := by
  have h0 := (hX 0 ⟨le_rfl, hY⟩).2
  have h1 := (hX Y ⟨hY, le_rfl⟩).2
  rw [measureReal_def, volume_boxA hs hY hX, ENNReal.toReal_ofReal (by nlinarith)]
  rfl

theorem vr_boxB {t X Y : ℝ} (hs : 0 < sin t) (hY : 0 ≤ Y)
    (hX : ∀ y ∈ Icc 0 Y, -X ≤ lB θ K t y ∧ lB θ K t y ≤ X) :
    volume.real (boxS X Y ∩ halfB θ K t) =
      Y * X + Y * ((innerC θ K t 0 + (0 - innerC θ K t 1) * (cos t / sin t)) +
        (innerC θ K t 0 + (Y - innerC θ K t 1) * (cos t / sin t))) / 2 := by
  have h0 := (hX 0 ⟨le_rfl, hY⟩).1
  have h1 := (hX Y ⟨hY, le_rfl⟩).1
  rw [measureReal_def, volume_boxB hs hY hX, ENNReal.toReal_ofReal (by nlinarith)]
  rfl

theorem vr_triW {t : ℝ} (hθ1 : π / 2 < θ) (hθπ : θ < π) (hs1 : 0 < sin (θ - t))
    (hs2 : 0 < sin t) (hq : 0 ≤ cornerH θ K t) :
    volume.real (triW θ K t) =
      innerC θ K t 1 * ((innerC θ K t 0 - (0 - innerC θ K t 1) * (cos (θ - t) / sin (θ - t))) -
        (innerC θ K t 0 + (0 - innerC θ K t 1) * (cos t / sin t))) / 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hk := cot_add_cot_pos hs1 hs2 hs
  have hnn : 0 ≤ cornerH θ K t * (rA θ K t 0 - lB θ K t 0) / 2 := by
    have e : rA θ K t 0 - lB θ K t 0 =
        cornerH θ K t * (cos (θ - t) / sin (θ - t) + cos t / sin t) := by
      unfold rA lB; ring
    rw [e]; positivity
  rw [measureReal_def, volume_triW hθ1 hθπ hs1 hs2 hq, ENNReal.toReal_ofReal hnn]
  rfl

theorem abs_aff_le {p h k y Y : ℝ} (hy : y ∈ Icc 0 Y) : |p - (y - h) * k| ≤ |p| + (Y + |h|) * |k| := by
  have h1 : |y - h| ≤ Y + |h| := by
    rw [abs_le]; constructor <;> cases abs_cases h <;> linarith [hy.1, hy.2]
  calc |p - (y - h) * k| ≤ |p| + |(y - h) * k| := abs_sub _ _
    _ = |p| + |y - h| * |k| := by rw [abs_mul]
    _ ≤ |p| + (Y + |h|) * |k| := by gcongr

theorem abs_aff_le' {p h k y Y : ℝ} (hy : y ∈ Icc 0 Y) : |p + (y - h) * k| ≤ |p| + (Y + |h|) * |k| := by
  have := abs_aff_le (p := p) (h := h) (k := -k) hy
  rwa [abs_neg, show p - (y - h) * -k = p + (y - h) * k by ring] at this

theorem segJ_floor {p q : ℝ²} (hp : p 1 = 0) (hq : q 1 = 0) : Acute.segJ p q = 0 := by
  simp [Acute.segJ, Acute.cross, hp, hq]

theorem intNonneg {r e : ℝ} (hre : r ≤ e) {G : ℝ → ℝ} (hG : ∀ x ∈ Ioo r e, 0 ≤ G x) :
    0 ≤ ∫ x in r..e, G x := by
  rw [intervalIntegral.integral_of_le hre, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo hG

/-! ## The main inequality -/

/-- **Theorem 19.4.8** in the form `|K| − |K ∩ N(K)| ≤ Q_θ + s²/2 ∫_φ^θ (F⁻)² + s²/2 ∫_0^χ (G⁻)²`. -/
theorem main_bound {φ χ a b : ℝ} (H : Hyp1948 θ K φ χ a b) :
    volume.real K - volume.real (K ∩ nicheI θ K) ≤
      QθI θ φ χ K (Bcut θ φ K) (DcutI χ K) +
        (∫ t in φ..θ, (sin θ ^ 2 / 2 * max (-armF θ K t) 0 ^ 2)) +
        ∫ t in (0 : ℝ)..χ, (sin θ ^ 2 / 2 * max (-armG θ K t) 0 ^ 2) := by
  have hKc := H.reg.isCap.isCompact
  have hs := H.sin_pos
  have ha := H.a_pos
  have hb := H.b_lt
  have hab := H.hab
  have hφ := H.hφ
  have hφa := H.hφa
  have hbχ := H.hbχ
  have hχ := H.hχ
  have hamem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have haI := H.mem_Ioo hamem
  have hbI := H.mem_Ioo hbmem
  -- the box
  set Y : ℝ := 2 with hYdef
  have hY : (1 : ℝ) < Y := by norm_num
  have hY0 : (0 : ℝ) ≤ Y := by norm_num
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (f := fun z : ℝ² => z 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
  set Bd : ℝ → ℝ := fun t => |innerC θ K t 0| +
    (Y + |cornerH θ K t|) * (|cos (θ - t) / sin (θ - t)| + |cos t / sin t|) with hBd
  have hBd0 : ∀ t, 0 ≤ Bd t := fun t => by simp only [hBd]; positivity
  set X : ℝ := |C| + 1 + Bd a + Bd b with hXdef
  have hXK : ∀ z ∈ K, -X < z 0 ∧ z 0 < X := by
    intro z hz
    have h1 : |z 0| ≤ C := by simpa [Real.norm_eq_abs] using hC z hz
    have h2 := hBd0 a
    have h3 := hBd0 b
    have h4 := le_abs_self C
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hXA : ∀ t, Bd t ≤ X → ∀ y ∈ Icc 0 Y, -X ≤ rA θ K t y ∧ rA θ K t y ≤ X := by
    intro t ht y hy
    have h := abs_aff_le (p := innerC θ K t 0) (h := cornerH θ K t)
      (k := cos (θ - t) / sin (θ - t)) hy
    have h' : (Y + |cornerH θ K t|) * |cos (θ - t) / sin (θ - t)| ≤
        (Y + |cornerH θ K t|) * (|cos (θ - t) / sin (θ - t)| + |cos t / sin t|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (cos t / sin t)]) (by positivity)
    have h2 : |innerC θ K t 0| + (Y + |cornerH θ K t|) * |cos (θ - t) / sin (θ - t)| ≤ X := by
      simp only [hBd] at ht; linarith
    have := abs_le.1 (h.trans h2)
    exact ⟨this.1, this.2⟩
  have hXB : ∀ t, Bd t ≤ X → ∀ y ∈ Icc 0 Y, -X ≤ lB θ K t y ∧ lB θ K t y ≤ X := by
    intro t ht y hy
    have h := abs_aff_le' (p := innerC θ K t 0) (h := cornerH θ K t)
      (k := cos t / sin t) hy
    have h' : (Y + |cornerH θ K t|) * |cos t / sin t| ≤
        (Y + |cornerH θ K t|) * (|cos (θ - t) / sin (θ - t)| + |cos t / sin t|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (cos (θ - t) / sin (θ - t))])
        (by positivity)
    have h2 : |innerC θ K t 0| + (Y + |cornerH θ K t|) * |cos t / sin t| ≤ X := by
      simp only [hBd] at ht; linarith
    have := abs_le.1 (h.trans h2)
    exact ⟨this.1, this.2⟩
  have hBa : Bd a ≤ X := by linarith [hBd0 b, abs_nonneg C]
  have hBb : Bd b ≤ X := by linarith [hBd0 a, abs_nonneg C]
  -- the areas of the box pieces
  have vAa := vr_boxA (K := K) (H.sinA_pos haI) hY0 (hXA a hBa)
  have vAb := vr_boxA (K := K) (H.sinA_pos hbI) hY0 (hXA b hBb)
  have vBa := vr_boxB (θ := θ) (K := K) (H.sinB_pos haI) hY0 (hXB a hBa)
  have vBb := vr_boxB (θ := θ) (K := K) (H.sinB_pos hbI) hY0 (hXB b hBb)
  have vTa := vr_triW (K := K) H.hθ1 H.hθπ (H.sinA_pos haI) (H.sinB_pos haI)
    (H.floor a ⟨hφa, by linarith⟩)
  have vTb := vr_triW (K := K) H.hθ1 H.hθπ (H.sinA_pos hbI) (H.sinB_pos hbI)
    (H.floor b ⟨by linarith, hbχ⟩)
  -- the integrated count
  have hcount := count_integrated (X := X) H hY hXK
  -- the fans
  have flB : volume.real (lowB θ K φ a) ≤
      ∫ t in φ..a, (sin θ * armF θ K t * mA0 θ K t + mA0 θ K t ^ 2 / 2) := by
    refine ENNReal.toReal_le_of_le_ofReal (intNonneg hφa fun x hx => ?_) (volume_lowB H)
    have hF := H.Fneg x ⟨hx.1.le, hx.2⟩
    have hq := H.floor x ⟨hx.1.le, by linarith [hx.2]⟩
    have hsx := H.sinA_pos (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : mA0 θ K x ≤ 0 := neg_nonpos.2 (div_nonneg hq hsx.le)
    have : 0 ≤ sin θ * armF θ K x * mA0 θ K x :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs.le hF.le) hm
    positivity
  have flD : volume.real (lowD θ K b χ) ≤
      ∫ t in b..χ, (-(sin θ * armG θ K t * mB0 θ K t) + mB0 θ K t ^ 2 / 2) := by
    refine ENNReal.toReal_le_of_le_ofReal (intNonneg hbχ fun x hx => ?_) (volume_lowD H)
    have hG := H.Gneg x ⟨hx.1, hx.2.le⟩
    have hq := H.floor x ⟨by linarith [hx.1], hx.2.le⟩
    have hsx := H.sinB_pos (t := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : 0 ≤ mB0 θ K x := div_nonneg hq hsx.le
    have : sin θ * armG θ K x * mB0 θ K x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le hG.le) hm
    have : 0 ≤ mB0 θ K x ^ 2 / 2 := by positivity
    linarith
  have fuA : volume.real (upA θ K a b Y) =
      ∫ t in a..b, (sin θ * armF θ K t * mAY θ K Y t + mAY θ K Y t ^ 2 / 2) := by
    rw [measureReal_def, volume_upA H hY, ENNReal.toReal_ofReal]
    refine intNonneg hab.le fun x hx => ?_
    have h1 := armF_nonneg_of_M H.hθ1 H.hθπ H.reg ha hab hb H.M (Ioo_subset_Icc_self hx)
    have h2 : 0 ≤ mAY θ K Y x := div_nonneg (by linarith [H.top x (Ioo_subset_Icc_self hx)])
      (H.sinA_pos (H.mem_Ioo (Ioo_subset_Icc_self hx))).le
    positivity
  have fuB : volume.real (upB θ K a b Y) =
      ∫ t in a..b, (-(sin θ * armG θ K t * mBY θ K Y t) + mBY θ K Y t ^ 2 / 2) := by
    rw [measureReal_def, volume_upB H hY, ENNReal.toReal_ofReal]
    refine intNonneg hab.le fun x hx => ?_
    have h1 := armG_nonneg_of_M H.hθ1 H.hθπ H.reg ha hab hb H.M (Ioo_subset_Icc_self hx)
    have h2 : mBY θ K Y x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith [H.top x (Ioo_subset_Icc_self hx)])
      (H.sinB_pos (H.mem_Ioo (Ioo_subset_Icc_self hx))).le
    have : sin θ * armG θ K x * mBY θ K Y x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.le h1) h2
    have : 0 ≤ mBY θ K Y x ^ 2 / 2 := by positivity
    linarith
  have fpB : volume.real (penB θ K φ) ≤
      ∫ t in φ..θ, (sin θ ^ 2 / 2 * max (-armF θ K t) 0 ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity) (volume_penB H)
  have fpD : volume.real (penD θ K χ) ≤
      ∫ t in (0 : ℝ)..χ, (sin θ ^ 2 / 2 * max (-armG θ K t) 0 ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity) (volume_penD H)
  -- the cycle integrals
  have hfa : ∀ t, innerC θ K t + mA0 θ K t • v (al θ t) = footAl θ K t := by
    intro t; unfold footAl mA0; rw [neg_smul, ← sub_eq_add_neg]
  have hfb : ∀ t, innerC θ K t + mB0 θ K t • v (be t) = footBe θ K t := fun t => rfl
  have c1 := H.cyc_lowB
  have c2 := H.cyc_lowD
  have c3 := H.cyc_upA Y
  have c4 := H.cyc_upB Y
  simp only [cycJ, hfa, hfb] at c1 c2 c3 c4
  have hsφ := H.sinA_pos (t := φ) ⟨hφ, by linarith⟩
  have hsχ := H.sinB_pos (t := χ) ⟨by linarith, hχ⟩
  rw [segJ_floor (footAl_one (H.sinA_pos haI).ne') (footAl_one hsφ.ne')] at c1
  rw [segJ_floor (footBe_one hsχ.ne') (footBe_one (H.sinB_pos hbI).ne')] at c2
  -- the additivity of `J(q|_I)`
  have hc1 := H.curveJ_add (r := φ) (s := a) (e := χ) hφ hφa (by linarith) hχ
  have hc2 := H.curveJ_add (r := a) (s := b) (e := χ) ha hab.le hbχ hχ
  -- the closing identity
  have hPa0 : ∀ t ∈ Ioo 0 θ, (innerC θ K t + mAY θ K Y t • v (al θ t)) 0 =
      innerC θ K t 0 - (Y - innerC θ K t 1) * (cos (θ - t) / sin (θ - t)) := by
    intro t _; rw [add_v_al_zero]; unfold mAY cornerH; ring
  have hPa1 : ∀ t ∈ Ioo 0 θ, (innerC θ K t + mAY θ K Y t • v (al θ t)) 1 = Y := by
    intro t ht; rw [add_v_al_one]; unfold mAY
    rw [div_mul_cancel₀ _ (H.sinA_pos ht).ne']; unfold cornerH; ring
  have hQa0 : ∀ t ∈ Ioo 0 θ, (innerC θ K t + mBY θ K Y t • v (be t)) 0 =
      innerC θ K t 0 + (Y - innerC θ K t 1) * (cos t / sin t) := by
    intro t _; rw [add_v_be_zero]; unfold mBY cornerH; ring
  have hQa1 : ∀ t ∈ Ioo 0 θ, (innerC θ K t + mBY θ K Y t • v (be t)) 1 = Y := by
    intro t ht; rw [add_v_be_one]; unfold mBY
    rw [div_mul_cancel₀ _ (H.sinB_pos ht).ne']; unfold cornerH; ring
  have hXa0 : footAl θ K a 0 = innerC θ K a 0 - (0 - innerC θ K a 1) * (cos (θ - a) / sin (θ - a)) := by
    rw [← hfa, add_v_al_zero]; unfold mA0 cornerH; ring
  have hXb0 : footBe θ K b 0 = innerC θ K b 0 + (0 - innerC θ K b 1) * (cos b / sin b) := by
    rw [← hfb, add_v_be_zero]; unfold mB0 cornerH; ring
  have hid := closing_identity (innerC θ K a) (innerC θ K b) (footAl θ K a) (footBe θ K b)
    (innerC θ K a + mAY θ K Y a • v (al θ a)) (innerC θ K b + mAY θ K Y b • v (al θ b))
    (innerC θ K a + mBY θ K Y a • v (be a)) (innerC θ K b + mBY θ K Y b • v (be b)) Y X
    (cos (θ - a) / sin (θ - a)) (cos a / sin a) (cos (θ - b) / sin (θ - b)) (cos b / sin b)
    hXa0 (footAl_one (H.sinA_pos haI).ne') (hPa0 a haI) (hPa1 a haI) (hPa0 b hbI) (hPa1 b hbI)
    hXb0 (footBe_one (H.sinB_pos hbI).ne') (hQa0 a haI) (hQa1 a haI) (hQa0 b hbI) (hQa1 b hbI)
  -- the tails
  have htail := tail_identity H.hθ1 H.hθπ H.reg.isCap hφ (by linarith) hχ H.admA H.admB
  have hKr : volume.real K = (volume K).toReal := rfl
  linarith

/-- **Theorem 19.4.8** (defect bound), with (O), from the hypotheses `Hyp1948`. -/
theorem areaI_le_of_hyp {φ χ a b m : ℝ} (H : Hyp1948 θ K φ χ a b) (hm : m ∈ Icc φ χ) :
    areaI θ K ≤ ENNReal.ofReal (Qpen θ φ χ m K (Bcut θ φ K) (DcutI χ K) + EendI θ K m) := by
  have hKc := H.reg.isCap.isCompact
  have hφθ : φ < θ := by linarith [H.hφa, H.hab, H.b_lt]
  have hχ0 : 0 < χ := by linarith [H.a_pos, H.hab, H.hbχ]
  have hmb := main_bound H
  have hχθ := H.hχ
  have hφ0 := H.hφ
  have hm1 := hm.1
  have hm2 := hm.2
  have hN : MeasurableSet (K ∩ nicheI θ K) :=
    hKc.isClosed.measurableSet.inter (isOpen_nicheI θ K).measurableSet
  have hdiff := measureReal_sdiff (μ := volume) (inter_subset_left : K ∩ nicheI θ K ⊆ K) hN
    hKc.measure_lt_top.ne
  rw [diff_self_inter] at hdiff
  -- splitting the penalty integrals at `m`
  have hF := continuousOn_armF_reg H.hθ1 H.hθπ H.reg
  have hG := continuousOn_armG_reg H.hθ1 H.hθπ H.reg
  have hFc : ContinuousOn (fun t => max (-armF θ K t) 0 ^ 2) (Icc 0 θ) :=
    (ContinuousOn.sup hF.neg continuousOn_const).pow 2
  have hGc : ContinuousOn (fun t => max (-armG θ K t) 0 ^ 2) (Icc 0 θ) :=
    (ContinuousOn.sup hG.neg continuousOn_const).pow 2
  have sF := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t => max (-armF θ K t) 0 ^ 2) (a := φ) (b := m) (c := θ)
    ((hFc.mono (Icc_subset_Icc H.hφ.le (by linarith [hm.2]))).intervalIntegrable_of_Icc hm.1)
    ((hFc.mono (Icc_subset_Icc (by linarith [hm.1]) le_rfl)).intervalIntegrable_of_Icc
      (by linarith [hm.2]))
  have sG := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t => max (-armG θ K t) 0 ^ 2) (a := 0) (b := m) (c := χ)
    ((hGc.mono (Icc_subset_Icc le_rfl (by linarith [hm.2]))).intervalIntegrable_of_Icc
      (by linarith [hm.1]))
    ((hGc.mono (Icc_subset_Icc (by linarith [hm.1]) H.hχ.le)).intervalIntegrable_of_Icc hm.2)
  rw [intervalIntegral.integral_const_mul] at hmb
  rw [intervalIntegral.integral_const_mul] at hmb
  have hfin : volume (K \ nicheI θ K) ≠ ⊤ :=
    ((measure_mono diff_subset).trans_lt hKc.measure_lt_top).ne
  show volume (K \ nicheI θ K) ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr : (volume (K \ nicheI θ K)).toReal = volume.real (K \ nicheI θ K) := rfl
  rw [hr, hdiff]
  unfold Qpen EendI
  rw [← sF, ← sG] at hmb
  nlinarith [hmb]

/-- **Theorem 19.4.8** with (O), from Lemma 19.1.1. -/
theorem thm1948O_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h1911 : Lem1911 θ) : Thm1948O θ := by
  intro K φ χ m hT hK hφ hφχ hχ hm hab hAφ hBχ _ _ hfloor htop hM hV hO
  have hφa := (adaptL_mem (θ := θ) (K := K) hm.1).1
  have hbχ := (adaptR_mem (θ := θ) (K := K) hm.2).2
  have H : Hyp1948 θ K φ χ (adaptL θ K φ m) (adaptR θ K χ m) :=
    { hθ1 := hθ1
      hθπ := hθπ
      tight := hT
      reg := hK
      h11 := h1911
      hφ := hφ
      hφa := hφa
      hab := hab
      hbχ := hbχ
      hχ := hχ
      admA := hAφ
      admB := hBχ
      floor := hfloor
      top := htop
      M := hM
      V := hV
      O := hO
      Fneg := fun t ht => armF_neg_of_lt_adaptL hm.1 ht
      Gneg := fun t ht => armG_neg_of_adaptR_lt hm.2 ht }
  exact areaI_le_of_hyp H hm

end AngledSofa.Obtuse.PatternI
