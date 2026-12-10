import SofaProof.Paper.Ch09_P961
import SofaProof.Obtuse.PatternI.S1961Conc
import SofaProof.Obtuse.PatternI.C2076Exp2023Asm

/-!
# Corollary 19.3.1 (Concavity with the arm correction), as printed

"Both `Q_θ` and `Q^pen_m` are concave on `L_θ`." Here `L_θ = L_θ(φ, χ)` for two cuts
`0 < φ < χ < θ` (Definition 19.2.1, `InTriplesI θ φ χ`), `m ∈ [φ, χ]`, and
`Q^pen_m = Q_θ + (s²/2) ∫_φ^m (F⁻)² + (s²/2) ∫_m^χ (G⁻)²` (`Qpen θ φ χ m`). Concavity on the
convex family `L_θ` means concavity along every Minkowski segment
`λ ↦ ((1 − λ)K + λK', (1 − λ)B + λB', (1 − λ)D + λD')`, `λ ∈ [0, 1]`, between two triples of
`L_θ` (Section 9.1); this is the form stated here. The range is the obtuse one of Chapter 19,
`π/2 < θ < π`.

The repository had the `Q_θ` half for the symmetric cuts `χ = θ − φ` (`cor1931_Qθ`). Here both
halves are proved for general cuts, following the printed proof:

* `QθI_mix_eq`: Proposition 9.6.1 along the segment (`Paper.prop961_of`), so `Q_θ` is the
  expression of Proposition 9.6.1 in the interpolated support data;
* `QθI_mix_quad`: **(19.9)**, `−Q̈_θ = s² ∫_φ^m Ḟ² + s² ∫_m^χ Ġ² + Σ_m`, from Theorem 9.6.2
  (`Paper.thm962_second_variation`, `Paper.thm962`) and `ξ = sḞ`, `η = sĠ` (`ae_xi_eq`,
  `ae_eta_eq`); `Σ_m ≥ 0` (`sigma_nonneg`);
* `armF_mix`, `armG_mix`: the arms vary affinely;
* `concave_Qpen`: adding `(s²/2)∫ F²`, `(s²/2)∫ G²` leaves second derivative `−Σ_m`, and
  subtracting `(s²/2)∫ (F⁺)²`, `(s²/2)∫ (G⁺)²`, which are convex in `λ` (`posInt_convex`), gives
  `Q^pen_m`;
* `corollary_19_3_1`: **Corollary 19.3.1**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19C1931

open Real Set Sofa MeasureTheory Filter AngledSofa.Acute AngledSofa.Obtuse
  AngledSofa.Obtuse.PatternI
open AngledSofa.Acute.Conc96 (dS lipschitz_dS_add)
open AngledSofa.Acute.Conc96.Sq (gR gL)
open scoped RealInnerProductSpace Interval

variable {θ φ χ : ℝ} {K B D K' B' D' : Set ℝ²}

/-! ## The arms along a Minkowski segment -/

/-- The arm `F` is affine along Minkowski segments (Lemma 9.1.2 for `sF = q · v_α − a'`). -/
theorem armF_mix (hA : IsCompact K) (hAne : K.Nonempty) (hB : IsCompact K')
    (hBne : K'.Nonempty) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (t : ℝ) :
    armF θ (mix l K K') t = (1 - l) * armF θ K t + l * armF θ K' t := by
  have hm : edgeMin (mix l K K') (al θ t) =
      (1 - l) * edgeMin K (al θ t) + l * edgeMin K' (al θ t) := by
    rw [← inner_vtxM_v, ← inner_vtxM_v, ← inner_vtxM_v, vtxM_mix hA hAne hB hBne hl0 hl1,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp
  unfold armF
  rw [Conc96.innerC_mix hA hAne hB hBne hl0 hl1, hm, inner_add_left, inner_smul_left,
    inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

/-- The arm `G` is affine along Minkowski segments. -/
theorem armG_mix (hA : IsCompact K) (hAne : K.Nonempty) (hB : IsCompact K')
    (hBne : K'.Nonempty) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (t : ℝ) :
    armG θ (mix l K K') t = (1 - l) * armG θ K t + l * armG θ K' t := by
  unfold armG
  rw [Conc96.innerC_mix hA hAne hB hBne hl0 hl1, edgeMax_mix hA hAne hB hBne hl0 hl1,
    inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

theorem aesm_armF (hK : IsCompact K) (hne : K.Nonempty) :
    AEStronglyMeasurable (armF θ K) volume := by
  have hm := (C2076.E2023.measurable_sFr (θ := θ) hK hne).div_const (sin θ)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [SideLimit.ae_edgeLength_al_eq_zero hK hne θ] with t ht
  have := C2076.E2023.sFr_sub_sFl θ K t
  rw [ht, neg_zero, sub_eq_zero] at this
  rw [C2076.E2023.armF_eq_sFl, this]

theorem aesm_armG (hK : IsCompact K) (hne : K.Nonempty) :
    AEStronglyMeasurable (armG θ K) volume :=
  (C2076.E2023.measurable_armG hK hne).aestronglyMeasurable

theorem abs_armF_le (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (hK : IsCompact K)
    (hne : K.Nonempty) {R : ℝ} (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) :
    |armF θ K t| ≤ C2076.E2023.Abd θ R / sin θ := by
  rw [C2076.E2023.armF_eq_sFl, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (C2076.E2023.abs_sFl_le hs hc hK hne hR t) hs.le

theorem abs_armG_le (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (hK : IsCompact K)
    (hne : K.Nonempty) {R : ℝ} (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) :
    |armG θ K t| ≤ C2076.E2023.Abd θ R / sin θ := by
  rw [C2076.E2023.armG_eq_sGr, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (C2076.E2023.abs_sGr_le hs hc hK hne hR t) hs.le

/-- A continuous function of two bounded a.e.-strongly measurable functions is interval
integrable. -/
theorem ii_comp {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hfM : ∀ t, |f t| ≤ M) (hgM : ∀ t, |g t| ≤ M)
    (Φ : ℝ × ℝ → ℝ) (hΦ : Continuous Φ) (a b : ℝ) :
    IntervalIntegrable (fun t => Φ (f t, g t)) volume a b := by
  have key : ∀ {e e' : ℝ}, e ≤ e' →
      IntervalIntegrable (fun t => Φ (f t, g t)) volume e e' := by
    intro e e' hee
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-M) M ×ˢ Icc (-M) M)).exists_bound_of_continuousOn hΦ.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hee]
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (hΦ.comp_aestronglyMeasurable (hf.prodMk hg)).restrict C ?_
    exact ae_of_all _ fun t => hC _ ⟨abs_le.1 (hfM t), abs_le.1 (hgM t)⟩
  rcases le_total a b with h | h
  · exact key h
  · exact (key h).symm

/-! ## Elementary convexity facts -/

/-- `(z⁻)² = z² − (z⁺)²`. -/
theorem negSq_eq (z : ℝ) : max (-z) 0 ^ 2 = z ^ 2 - max z 0 ^ 2 := by
  rcases le_total z 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

/-- `x ↦ (x⁺)²` is convex. -/
theorem posSq_convex {p q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (a * p + b * q) 0 ^ 2 ≤ a * max p 0 ^ 2 + b * max q 0 ^ 2 := by
  have hP := le_max_right p 0
  have hP' := le_max_left p 0
  have hQ := le_max_right q 0
  have hQ' := le_max_left q 0
  have h1 : max (a * p + b * q) 0 ≤ a * max p 0 + b * max q 0 :=
    max_le (by nlinarith) (add_nonneg (mul_nonneg ha hP) (mul_nonneg hb hQ))
  have h0 : 0 ≤ max (a * p + b * q) 0 := le_max_right _ _
  have h2 : max (a * p + b * q) 0 ^ 2 ≤ (a * max p 0 + b * max q 0) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have h3 : (a * max p 0 + b * max q 0) ^ 2 ≤ a * max p 0 ^ 2 + b * max q 0 ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg ha hb, sq_nonneg (max p 0 - max q 0),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max p 0 - max q 0))]
  linarith

/-- A quadratic `c₀ + c₁λ + c₂λ²` with `c₂ ≤ 0` is concave on `[0, 1]`. -/
theorem concaveOn_quad {f : ℝ → ℝ} {c0 c1 c2 : ℝ} (hc2 : c2 ≤ 0)
    (hf : ∀ l ∈ Icc (0:ℝ) 1, f l = c0 + c1 * l + c2 * l ^ 2) : ConcaveOn ℝ (Icc 0 1) f := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Icc (0:ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  rw [hf x hx, hf y hy, hf _ hxy]
  obtain rfl : b = 1 - a := by linarith
  have key := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  nlinarith [mul_nonneg (neg_nonneg.2 hc2) key]

section Pen

variable {F0 d : ℝ → ℝ} (hF : AEStronglyMeasurable F0 volume) (hd : AEStronglyMeasurable d volume)
  {M : ℝ} (hFM : ∀ t, |F0 t| ≤ M) (hdM : ∀ t, |d t| ≤ M)
include hF hd hFM hdM

/-- With `F_λ = F₀ + λ d`: `∫ (F_λ⁻)² = ∫ F₀² + λ ∫ 2F₀d + λ² ∫ d² − ∫ (F_λ⁺)²`. -/
theorem pen_expand (lo hi l : ℝ) :
    ∫ t in lo..hi, max (-(F0 t + l * d t)) 0 ^ 2 =
      (∫ t in lo..hi, F0 t ^ 2) + l * (∫ t in lo..hi, 2 * F0 t * d t) +
        l ^ 2 * (∫ t in lo..hi, d t ^ 2) - ∫ t in lo..hi, max (F0 t + l * d t) 0 ^ 2 := by
  have i1 : IntervalIntegrable (fun t => (F0 t + l * d t) ^ 2) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => (z.1 + l * z.2) ^ 2) (by fun_prop) lo hi
  have i2 : IntervalIntegrable (fun t => max (F0 t + l * d t) 0 ^ 2) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => max (z.1 + l * z.2) 0 ^ 2) (by fun_prop) lo hi
  have j0 : IntervalIntegrable (fun t => F0 t ^ 2) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => z.1 ^ 2) (by fun_prop) lo hi
  have j1 : IntervalIntegrable (fun t => 2 * F0 t * d t) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => 2 * z.1 * z.2) (by fun_prop) lo hi
  have j2 : IntervalIntegrable (fun t => d t ^ 2) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => z.2 ^ 2) (by fun_prop) lo hi
  have e : (fun t => max (-(F0 t + l * d t)) 0 ^ 2) =
      fun t => (F0 t + l * d t) ^ 2 - max (F0 t + l * d t) 0 ^ 2 :=
    funext fun t => negSq_eq _
  rw [e, intervalIntegral.integral_sub i1 i2,
    Paper.thm962_integral_quad (F := fun t => (F0 t + l * d t) ^ 2)
      (P0 := fun t => F0 t ^ 2) (P1 := fun t => 2 * F0 t * d t) (P2 := fun t => d t ^ 2)
      (ae_of_all _ fun t _ => by ring) j0 j1 j2]

/-- `λ ↦ ∫ (F_λ⁺)²` is convex. -/
theorem posInt_convex {lo hi : ℝ} (hlh : lo ≤ hi) {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∫ t in lo..hi, max (F0 t + (a * x + b * y) * d t) 0 ^ 2 ≤
      a * (∫ t in lo..hi, max (F0 t + x * d t) 0 ^ 2) +
        b * ∫ t in lo..hi, max (F0 t + y * d t) 0 ^ 2 := by
  have ix : IntervalIntegrable (fun t => max (F0 t + x * d t) 0 ^ 2) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => max (z.1 + x * z.2) 0 ^ 2) (by fun_prop) lo hi
  have iy : IntervalIntegrable (fun t => max (F0 t + y * d t) 0 ^ 2) volume lo hi :=
    ii_comp hF hd hFM hdM (fun z => max (z.1 + y * z.2) 0 ^ 2) (by fun_prop) lo hi
  have ixy : IntervalIntegrable (fun t => max (F0 t + (a * x + b * y) * d t) 0 ^ 2) volume
      lo hi :=
    ii_comp hF hd hFM hdM (fun z => max (z.1 + (a * x + b * y) * z.2) 0 ^ 2) (by fun_prop) lo hi
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ix.const_mul a) (iy.const_mul b)]
  refine intervalIntegral.integral_mono_on hlh ixy ((ix.const_mul a).add (iy.const_mul b))
    fun t _ => ?_
  have e : F0 t + (a * x + b * y) * d t = a * (F0 t + x * d t) + b * (F0 t + y * d t) := by
    linear_combination (-(F0 t)) * hab
  rw [e]
  exact posSq_convex ha hb hab

end Pen

/-- `Σ_m ≥ 0` for `m ∈ [φ, χ]`. -/
theorem sigma_nonneg (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π) {m : ℝ}
    (hm : m ∈ Icc φ χ) (x y ϖ ϱ : ℝ → ℝ) : 0 ≤ Paper.thm962Sigma θ φ χ m x y ϖ ϱ := by
  have hpi := pi_pos
  have hm0 : 0 < m := by linarith [hm.1]
  have hmθ : m < θ := by linarith [hm.2]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ
  have hsm : 0 < sin m := sin_pos_of_pos_of_lt_pi hm0 (by linarith)
  have hsθm : 0 < sin (θ - m) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  unfold Paper.thm962Sigma
  have i1 := intervalIntegral.integral_nonneg (μ := volume) hφ0.le
    fun t _ => sq_nonneg (deriv x t + x t * gR θ t)
  have i2 := intervalIntegral.integral_nonneg (μ := volume) hmθ.le
    fun t _ => sq_nonneg (deriv x t + x t * gR θ t)
  have i3 := intervalIntegral.integral_nonneg (μ := volume) (hφχ.trans hχθ).le
    fun t _ => sq_nonneg (deriv ϖ t + ϖ t * gR θ t)
  have i4 := intervalIntegral.integral_nonneg (μ := volume) hm0.le
    fun t _ => sq_nonneg (deriv y t - y t * gL 0 t)
  have i5 := intervalIntegral.integral_nonneg (μ := volume) hχθ.le
    fun t _ => sq_nonneg (deriv y t - y t * gL 0 t)
  have i6 := intervalIntegral.integral_nonneg (μ := volume) (hφ0.trans hφχ).le
    fun t _ => sq_nonneg (deriv ϱ t - ϱ t * gL 0 t)
  have i7 : 0 ≤ sin θ * ((x m * sin m + y m * sin (θ - m)) / sin θ) ^ 2 / (sin m * sin (θ - m)) :=
    by positivity
  linarith

/-! ## The support data along a segment -/

/-- The support data of two triples are Lipschitz, and their differences satisfy the end
conditions (19.8) = (9.3). -/
theorem triple_data (hP : InTriplesI θ φ χ K B D) (hP' : InTriplesI θ φ χ K' B' D') :
    (∃ La Lb Lp Lr : NNReal, LipschitzWith La (suppA θ K) ∧ LipschitzWith Lb (suppB K) ∧
      LipschitzWith Lp (fun t => supportFn B (al θ t + π)) ∧
      LipschitzWith Lr (fun t => supportFn D (be t + π))) ∧
    (∃ Lx Ly Lp Lr : NNReal, LipschitzWith Lx (fun t => dS K K' (al θ t)) ∧
      LipschitzWith Ly (fun t => dS K K' (be t)) ∧
      LipschitzWith Lp (fun t => dS B B' (al θ t + π)) ∧
      LipschitzWith Lr (fun t => dS D D' (be t + π))) ∧
    dS K K' (al θ θ) = 0 ∧ dS K K' (be 0) = 0 ∧ dS B B' (al θ θ + π) = 0 ∧
    dS B B' (al θ φ + π) = -dS K K' (al θ φ) ∧ dS D D' (be 0 + π) = 0 ∧
    dS D D' (be χ + π) = -dS K K' (be χ) := by
  have hKcap := hP.cap
  have hK'cap := hP'.cap
  have ep : ∀ X : Set ℝ², (fun t => supportFn X (t + (π / 2 - θ + π))) =
      fun t => supportFn X (al θ t + π) := fun X => funext fun t => by simp only [al]; ring_nf
  have er : ∀ X : Set ℝ², (fun t => supportFn X (t + (π / 2 + π))) =
      fun t => supportFn X (be t + π) := fun X => funext fun t => by simp only [be]; ring_nf
  have ep' : (fun t => dS B B' (t + (π / 2 - θ + π))) = fun t => dS B B' (al θ t + π) :=
    funext fun t => by simp only [al]; ring_nf
  have er' : (fun t => dS D D' (t + (π / 2 + π))) = fun t => dS D D' (be t + π) :=
    funext fun t => by simp only [be]; ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_, triplesI_dS_B hP hP', ?_, triplesI_dS_D hP hP'⟩
  · obtain ⟨La, ha⟩ := lipschitzWith_supportFn_add hKcap.isCompact hKcap.nonempty (π / 2 - θ)
    obtain ⟨Lb, hb⟩ := lipschitzWith_supportFn_add hKcap.isCompact hKcap.nonempty (π / 2)
    obtain ⟨Lp, hp⟩ := lipschitzWith_supportFn_add hP.body_B.isCompact hP.body_B.nonempty
      (π / 2 - θ + π)
    obtain ⟨Lr, hr⟩ := lipschitzWith_supportFn_add hP.body_D.isCompact hP.body_D.nonempty
      (π / 2 + π)
    rw [ep] at hp
    rw [er] at hr
    exact ⟨La, Lb, Lp, Lr, ha, hb, hp, hr⟩
  · obtain ⟨Lx, hx⟩ := lipschitz_dS_add hKcap.isCompact hKcap.nonempty hK'cap.isCompact
      hK'cap.nonempty (π / 2 - θ)
    obtain ⟨Ly, hy⟩ := lipschitz_dS_add hKcap.isCompact hKcap.nonempty hK'cap.isCompact
      hK'cap.nonempty (π / 2)
    obtain ⟨Lp, hp⟩ := lipschitz_dS_add hP.body_B.isCompact hP.body_B.nonempty
      hP'.body_B.isCompact hP'.body_B.nonempty (π / 2 - θ + π)
    obtain ⟨Lr, hr⟩ := lipschitz_dS_add hP.body_D.isCompact hP.body_D.nonempty
      hP'.body_D.isCompact hP'.body_D.nonempty (π / 2 + π)
    rw [ep'] at hp
    rw [er'] at hr
    exact ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr⟩
  · simp only [al_self, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [be_zero, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [al_self, show π / 2 + π = 3 * π / 2 by ring, dS, triplesI_B_floor hP,
      triplesI_B_floor hP', sub_self]
  · simp only [be_zero, show π / 2 + π = 3 * π / 2 by ring, dS, triplesI_D_floor hP,
      triplesI_D_floor hP', sub_self]

section Segment

variable (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ)
  (hP : InTriplesI θ φ χ K B D) (hP' : InTriplesI θ φ χ K' B' D')

include hθ1 hθ2 hφ0 hφχ hχθ hP hP' in
/-- **Proposition 9.6.1 along a Minkowski segment of `L_θ(φ, χ)`**: `Q_θ` of the combination
is the expression of Proposition 9.6.1 in the interpolated support data. -/
theorem QθI_mix_eq {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    QθI θ φ χ (mix l K K') (mix l B B') (mix l D D') =
      Paper.thm962Q θ φ χ (fun t => suppA θ K t + l * dS K K' (al θ t))
        (fun t => suppB K t + l * dS K K' (be t))
        (fun t => supportFn B (al θ t + π) + l * dS B B' (al θ t + π))
        (fun t => supportFn D (be t + π) + l * dS D D' (be t + π)) := by
  have hKc := hP.cap.isCompact
  have hKne := hP.cap.nonempty
  have hK'c := hP'.cap.isCompact
  have hK'ne := hP'.cap.nonempty
  obtain ⟨X, hX⟩ := capI_gapR hθ1 hθ2 hP.cap hP.grounded
  obtain ⟨X', hX'⟩ := capI_gapR hθ1 hθ2 hP'.cap hP'.grounded
  obtain ⟨Y, hY⟩ := capI_gapL hθ1 hθ2 hP.cap hP.grounded
  obtain ⟨Y', hY'⟩ := capI_gapL hθ1 hθ2 hP'.cap hP'.grounded
  have mK := supportFn_mix hKc hKne hK'c hK'ne hl0 hl1
  have mB := supportFn_mix hP.body_B.isCompact hP.body_B.nonempty hP'.body_B.isCompact
    hP'.body_B.nonempty hl0 hl1
  have mD := supportFn_mix hP.body_D.isCompact hP.body_D.nonempty hP'.body_D.isCompact
    hP'.body_D.nonempty hl0 hl1
  have key := Paper.prop961_of hφ0 (hφχ.trans hχθ) (hφ0.trans hφχ) hθ2
    (isCompact_mix hKc hK'c) (convex_mix hP.cap.convex hP'.cap.convex) (nonempty_mix hKne hK'ne)
    (by rw [mK, hP.cap.supp_top, hP'.cap.supp_top]; ring)
    (X := (1 - l) * X + l * X') (Y := (1 - l) * Y + l * Y')
    (fun ψ hψ => by rw [mK, hX ψ hψ, hX' ψ hψ]; ring)
    (fun ψ hψ => by rw [mK, hY ψ hψ, hY' ψ hψ]; ring)
    (isCompact_mix hP.body_B.isCompact hP'.body_B.isCompact)
    (nonempty_mix hP.body_B.nonempty hP'.body_B.nonempty)
    (isCompact_mix hP.body_D.isCompact hP'.body_D.isCompact)
    (nonempty_mix hP.body_D.nonempty hP'.body_D.nonempty)
    (by rw [mK, mB]; linear_combination (1 - l) * hP.wallB_left + l * hP'.wallB_left)
    (by rw [mK, mB]; linear_combination (1 - l) * hP.wallB_right + l * hP'.wallB_right)
    (by rw [mK, mD]; linear_combination (1 - l) * hP.wallD_left + l * hP'.wallD_left)
    (by rw [mK, mD]; linear_combination (1 - l) * hP.wallD_right + l * hP'.wallD_right)
  rw [key]
  congr 1 <;> funext t <;> simp only [suppA, suppB, dS, mK, mB, mD] <;> ring


include hθ1 hθ2 hφ0 hφχ hχθ hP hP' in
/-- **(19.9)** along a Minkowski segment of `L_θ(φ, χ)`, for any split `m ∈ [φ, χ]`:
`Q_θ` is a quadratic polynomial in `λ` with `−Q̈_θ = s² ∫_φ^m Ḟ² + s² ∫_m^χ Ġ² + Σ_m`
(Theorem 9.6.2 with `ξ = sḞ`, `η = sĠ`). -/
theorem QθI_mix_quad {m : ℝ} (hm : m ∈ Icc φ χ) :
    ∃ c0 c1 : ℝ, ∀ l ∈ Icc (0:ℝ) 1,
      QθI θ φ χ (mix l K K') (mix l B B') (mix l D D') =
        c0 + c1 * l - (1 / 2) * (sin θ ^ 2 * (∫ t in φ..m, (armF θ K' t - armF θ K t) ^ 2) +
          sin θ ^ 2 * (∫ t in m..χ, (armG θ K' t - armG θ K t) ^ 2) +
          Paper.thm962Sigma θ φ χ m (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
            (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π))) * l ^ 2 := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  obtain ⟨⟨La, Lb, Lp', Lr', ha, hb, hp', hr'⟩, ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr⟩,
    c1, c2, c3, c4, c5, c6⟩ := triple_data hP hP'
  obtain ⟨Bc, hBc⟩ := Paper.thm962_second_variation (φ := φ) (χ := χ) hs.ne' ha hb hp' hr'
    hx hy hp hr
  obtain ⟨-, -, -, -, -, -, -, -, hN⟩ := Paper.thm962 hφ0 hφχ hχθ hθ2 hx hy hp hr c1 c2 c3 c4
    c5 c6 hm
  have aξ := ae_xi_eq hs.ne' hP.cap.isCompact hP.cap.nonempty hP'.cap.isCompact
    hP'.cap.nonempty
  have aη := ae_eta_eq hs.ne' hP.cap.isCompact hP.cap.nonempty hP'.cap.isCompact
    hP'.cap.nonempty
  have kξ : ∫ t in φ..m, ((dS K K' (be t) - cos θ * dS K K' (al θ t)) / sin θ -
      deriv (fun t => dS K K' (al θ t)) t) ^ 2 =
      sin θ ^ 2 * ∫ t in φ..m, (armF θ K' t - armF θ K t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [aξ] with t ht _
    rw [ht]; ring
  have kη : ∫ t in m..χ, (deriv (fun t => dS K K' (be t)) t +
      (dS K K' (al θ t) - cos θ * dS K K' (be t)) / sin θ) ^ 2 =
      sin θ ^ 2 * ∫ t in m..χ, (armG θ K' t - armG θ K t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [aη] with t ht _
    rw [ht]; ring
  refine ⟨Paper.thm962Q θ φ χ (suppA θ K) (suppB K) (fun t => supportFn B (al θ t + π))
    (fun t => supportFn D (be t + π)), Bc, fun l hl => ?_⟩
  rw [QθI_mix_eq hθ1 hθ2 hφ0 hφχ hχθ hP hP' hl.1 hl.2, hBc l, hN, kξ, kη]

include hθ1 hθ2 hφ0 hφχ hχθ hP hP' in
/-- **Corollary 19.3.1** for `Q_θ`: concave along every Minkowski segment of `L_θ(φ, χ)`. -/
theorem concave_QθI :
    ConcaveOn ℝ (Icc 0 1) (fun l => QθI θ φ χ (mix l K K') (mix l B B') (mix l D D')) := by
  have hm : φ ∈ Icc φ χ := ⟨le_rfl, hφχ.le⟩
  obtain ⟨c0, c1, h⟩ := QθI_mix_quad hθ1 hθ2 hφ0 hφχ hχθ hP hP' hm
  have hSig := sigma_nonneg hφ0 hφχ hχθ hθ2 hm (fun t => dS K K' (al θ t))
    (fun t => dS K K' (be t)) (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π))
  have i1 := intervalIntegral.integral_nonneg (μ := volume) (le_refl φ)
    fun t _ => sq_nonneg (armF θ K' t - armF θ K t)
  have i2 := intervalIntegral.integral_nonneg (μ := volume) hφχ.le
    fun t _ => sq_nonneg (armG θ K' t - armG θ K t)
  have hs2 := sq_nonneg (sin θ)
  refine concaveOn_quad (c0 := c0) (c1 := c1)
    (c2 := -(1 / 2) * (sin θ ^ 2 * (∫ t in φ..φ, (armF θ K' t - armF θ K t) ^ 2) +
      sin θ ^ 2 * (∫ t in φ..χ, (armG θ K' t - armG θ K t) ^ 2) +
      Paper.thm962Sigma θ φ χ φ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
        (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π)))) ?_
    (fun l hl => by rw [h l hl]; ring)
  nlinarith [mul_nonneg hs2 i1, mul_nonneg hs2 i2]

include hθ1 hθ2 hφ0 hφχ hχθ hP hP' in
/-- **Corollary 19.3.1** for `Q^pen_m`: concave along every Minkowski segment of `L_θ(φ, χ)`,
for every `m ∈ [φ, χ]`. -/
theorem concave_Qpen {m : ℝ} (hm : m ∈ Icc φ χ) :
    ConcaveOn ℝ (Icc 0 1)
      (fun l => Qpen θ φ χ m (mix l K K') (mix l B B') (mix l D D')) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith : (0:ℝ) ≤ θ) le_rfl hθ2
    rw [cos_pi] at this; linarith
  have hKc := hP.cap.isCompact
  have hKne := hP.cap.nonempty
  have hK'c := hP'.cap.isCompact
  have hK'ne := hP'.cap.nonempty
  obtain ⟨R, -, hR⟩ := exists_radius hKc hKne
  obtain ⟨R', -, hR'⟩ := exists_radius hK'c hK'ne
  have hR0 : ∀ p ∈ K, ‖p‖ ≤ max R R' := fun p hp => (hR p hp).trans (le_max_left _ _)
  have hR0' : ∀ p ∈ K', ‖p‖ ≤ max R R' := fun p hp => (hR' p hp).trans (le_max_right _ _)
  set M0 := C2076.E2023.Abd θ (max R R') / sin θ with hM0def
  have bF := abs_armF_le hs hc hKc hKne hR0
  have bF' := abs_armF_le hs hc hK'c hK'ne hR0'
  have bG := abs_armG_le hs hc hKc hKne hR0
  have bG' := abs_armG_le hs hc hK'c hK'ne hR0'
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (bF 0)
  set dF := fun t => armF θ K' t - armF θ K t with hdF
  set dG := fun t => armG θ K' t - armG θ K t with hdG
  have bF2 : ∀ t, |armF θ K t| ≤ 2 * M0 := fun t => (bF t).trans (by linarith)
  have bG2 : ∀ t, |armG θ K t| ≤ 2 * M0 := fun t => (bG t).trans (by linarith)
  have bdF : ∀ t, |dF t| ≤ 2 * M0 := fun t => (abs_sub _ _).trans (by linarith [bF t, bF' t])
  have bdG : ∀ t, |dG t| ≤ 2 * M0 := fun t => (abs_sub _ _).trans (by linarith [bG t, bG' t])
  have mF := aesm_armF (θ := θ) hKc hKne
  have mG := aesm_armG (θ := θ) hKc hKne
  have mdF : AEStronglyMeasurable dF volume := (aesm_armF hK'c hK'ne).sub mF
  have mdG : AEStronglyMeasurable dG volume := (aesm_armG hK'c hK'ne).sub mG
  obtain ⟨c0, c1, hQ⟩ := QθI_mix_quad hθ1 hθ2 hφ0 hφχ hχθ hP hP' hm
  have hSig := sigma_nonneg hφ0 hφχ hχθ hθ2 hm (fun t => dS K K' (al θ t))
    (fun t => dS K K' (be t)) (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π))
  set Sm := Paper.thm962Sigma θ φ χ m (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
    (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π))
  -- the representation along the segment
  have rep : ∀ l ∈ Icc (0:ℝ) 1, Qpen θ φ χ m (mix l K K') (mix l B B') (mix l D D') =
      (c0 + sin θ ^ 2 / 2 * ((∫ t in φ..m, armF θ K t ^ 2) + ∫ t in m..χ, armG θ K t ^ 2)) +
        (c1 + sin θ ^ 2 / 2 * ((∫ t in φ..m, 2 * armF θ K t * dF t) +
          ∫ t in m..χ, 2 * armG θ K t * dG t)) * l - (1 / 2) * Sm * l ^ 2 -
        sin θ ^ 2 / 2 * (∫ t in φ..m, max (armF θ K t + l * dF t) 0 ^ 2) -
        sin θ ^ 2 / 2 * (∫ t in m..χ, max (armG θ K t + l * dG t) 0 ^ 2) := by
    intro l hl
    have eF : ∀ t, armF θ (mix l K K') t = armF θ K t + l * dF t := fun t => by
      rw [armF_mix hKc hKne hK'c hK'ne hl.1 hl.2]; simp only [hdF]; ring
    have eG : ∀ t, armG θ (mix l K K') t = armG θ K t + l * dG t := fun t => by
      rw [armG_mix hKc hKne hK'c hK'ne hl.1 hl.2]; simp only [hdG]; ring
    unfold Qpen
    simp only [eF, eG]
    rw [hQ l hl, pen_expand mF mdF bF2 bdF, pen_expand mG mdG bG2 bdG]
    ring
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Icc (0:ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  rw [rep x hx, rep y hy, rep _ hxy]
  have cF := posInt_convex mF mdF bF2 bdF hm.1 (x := x) (y := y) ha hb hab
  have cG := posInt_convex mG mdG bG2 bdG hm.2 (x := x) (y := y) ha hb hab
  have hc2 : 0 ≤ sin θ ^ 2 / 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left cF hc2
  have h2 := mul_le_mul_of_nonneg_left cG hc2
  obtain rfl : b = 1 - a := by linarith
  have key := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  nlinarith [mul_nonneg hSig key]

include hθ1 hθ2 hφ0 hφχ hχθ hP hP' in
/-- **Corollary 19.3.1** (Concavity with the arm correction), as printed: for
`π/2 < θ < π`, cuts `0 < φ < χ < θ` and any two triples `(K, B, D)`, `(K', B', D')` of
`L_θ(φ, χ)`, `Q_θ` and, for every split `m ∈ [φ, χ]`, `Q^pen_m` are concave along the
Minkowski segment joining them. -/
theorem corollary_19_3_1 :
    ConcaveOn ℝ (Icc 0 1) (fun l => QθI θ φ χ (mix l K K') (mix l B B') (mix l D D')) ∧
    ∀ m ∈ Icc φ χ, ConcaveOn ℝ (Icc 0 1)
      (fun l => Qpen θ φ χ m (mix l K K') (mix l B B') (mix l D D')) :=
  ⟨concave_QθI hθ1 hθ2 hφ0 hφχ hχθ hP hP', fun _ hm =>
    concave_Qpen hθ1 hθ2 hφ0 hφχ hχθ hP hP' hm⟩

end Segment

end AngledSofa.Obtuse.PatternI.Ch19C1931
