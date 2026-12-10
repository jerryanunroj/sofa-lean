import SofaProof.Obtuse.PartialII.KappaCap
import SofaProof.Obtuse.PatternII.Crossings
import SofaProof.Obtuse.PatternII.Concavity

/-!
# Chapter 18: `Q_ϰ` is invariant under horizontal translation

The remark after Definition 18.3.1: the extended corner path starts on the upper line and ends
on the lower one, so `Q_ϰ(K)` is invariant under horizontal translation (`qKTranslate`).

Every `ϰ`-cap is a cap in the sense of Definition 17.1.2 (`IsCapK.isCapII`), so the tools of
Chapter 17 (the right boundary `x_K`, Lipschitz corners) apply.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute intervalIntegral Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ κ : ℝ}

/-- A subset of `H` bounded on the right is bounded in every direction `e` with `e₁ ≥ 0`,
`|e₂| ≤ 1`. -/
theorem bddAbove_inner_of_Hc {K : Set ℝ²} (hH : K ⊆ Hc) {M : ℝ} (hM : ∀ z ∈ K, z 0 ≤ M)
    {e : ℝ²} (he0 : 0 ≤ e 0) (he1 : |e 1| ≤ 1) : BddAbove ((fun z => ⟪z, e⟫) '' K) := by
  refine ⟨M * e 0 + 1 / 2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 : z 0 * e 0 ≤ M * e 0 := mul_le_mul_of_nonneg_right (hM z hz) he0
  have h2 : |z 1| ≤ 1 / 2 := abs_le.2 (hH hz)
  have h3 : z 1 * e 1 ≤ 1 / 2 := (le_abs_self _).trans (by
    rw [abs_mul]; nlinarith [abs_nonneg (z 1), abs_nonneg (e 1)])
  simp only [inner_eq]
  linarith

/-- A `ϰ`-cap with `0 ≤ ϰ ≤ γ` is a cap of Definition 17.1.2. -/
theorem IsCapK.isCapII (_h1 : θ < π) (hθ : 0 ≤ θ) (hκ : κ ≤ π - θ) {K : Set ℝ²}
    (hK : IsCapK θ κ K) : IsCapII θ K := by
  obtain ⟨M, hM⟩ := hK.bddAbove
  have hM' : ∀ z ∈ K, z 0 ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  have hb : ∀ t ∈ Icc 0 (π - θ), BddAbove ((fun z => ⟪z, e1 θ t⟫) '' K) ∧
      BddAbove ((fun z => ⟪z, e2 t⟫) '' K) := by
    intro t ht
    refine ⟨bddAbove_inner_of_Hc hK.subset hM' ?_ ?_, bddAbove_inner_of_Hc hK.subset hM' ?_ ?_⟩
    · rw [e1_zero]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    · rw [e1_one, abs_neg]; exact abs_cos_le_one _
    · rw [e2_zero]; exact sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    · rw [e2_one, abs_neg]; exact abs_cos_le_one _
  refine ⟨hK.isClosed, hK.convex, hK.nonempty, hK.subset, hK.bddAbove, ?_⟩
  refine Subset.antisymm (subset_capII hK.subset hb) fun z hz => ?_
  rw [hK.eq_capK, mem_capK_iff]
  refine ⟨hz.1, fun t ht => capII_subset_halfplanes ⟨ht.1, ht.2.trans hκ⟩ hz⟩

/-- `b_K(0) = 1/2` for a set in `H` meeting the lower line. -/
theorem dataB_zero_of_fullHeight {K : Set ℝ²} (hH : K ⊆ Hc) (hFH : IsFullHeight K) :
    dataB K 0 = 1 / 2 := by
  obtain ⟨-, ⟨z, hz, ez⟩⟩ := hFH
  have he : ∀ w : ℝ², ⟪w, e2 0⟫ = -w 1 := fun w => by
    rw [inner_eq, e2_zero, e2_one, sin_zero, cos_zero]; ring
  refine le_antisymm (csSup_le ⟨_, z, hz, rfl⟩ ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    simp only [he]
    linarith [(hH hw).1]
  · have hbd : BddAbove ((fun z => ⟪z, e2 0⟫) '' K) :=
      ⟨1 / 2, by rintro _ ⟨w, hw, rfl⟩; simp only [he]; linarith [(hH hw).1]⟩
    have : ⟪z, e2 0⟫ ≤ dataB K 0 := le_csSup hbd ⟨z, hz, rfl⟩
    rw [he, ez] at this
    linarith

/-- The extended corner path starts on the upper line: `q₂(0) = 1/2`. -/
theorem qII_zero_one (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) {K : Set ℝ²} (hH : K ⊆ Hc)
    (hFH : IsFullHeight K) : qII K θ 0 1 = 1 / 2 := by
  have h := inner_sub_qII_e2 hs hc K 0 0
  rw [dataB_zero_of_fullHeight hH hFH, zero_sub, inner_neg_left, inner_zero_left, inner_eq,
    e2_zero, e2_one, sin_zero, cos_zero] at h
  linarith

section Translate

variable (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ) {K : Set ℝ²}
  (hK : IsCapK θ κ K) (x₀ : ℝ)
include h0 h1 hκ0 hκ1 hK

/-- The right boundary of a horizontal translate. -/
theorem xK_translate {h : ℝ} (hh : h ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    xK ((· + !₂[x₀, 0]) '' K) h = xK K h + x₀ := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hv : (!₂[x₀, 0] : ℝ²) 1 = 0 := by simp
  have hK' := hK.translate hv
  have hI := hK.isCapII h1 hθ hκ1.le
  have hI' := hK'.isCapII h1 hθ hκ1.le
  refine le_antisymm ?_ ?_
  · have hm := Crossings.xK_mem hI' hθ hK'.fullHeight hh
    rw [mem_translate_iff] at hm
    have := Crossings.le_xK hI hm
    generalize xK ((· + !₂[x₀, 0]) '' K) h = X at hm this ⊢
    simp at this
    linarith
  · have hm := Crossings.xK_mem hI hθ hK.fullHeight hh
    have hm' : !₂[xK K h + x₀, h] ∈ (· + !₂[x₀, 0]) '' K := by
      rw [mem_translate_iff]; convert hm using 1; ext i; fin_cases i <;> simp
    have := Crossings.le_xK hI' hm'
    simpa using this

/-- **Remark after Definition 18.3.1**: `Q_ϰ` is invariant under horizontal translation. -/
theorem QK_translate : QK ((· + !₂[x₀, 0]) '' K) θ κ = QK K θ κ := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1).ne'
  have hc := (one_add_cos_pos hθ h1).ne'
  have hsk : sin (θ + κ) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)).ne'
  set v : ℝ² := !₂[x₀, 0]
  have hv : v 1 = 0 := by simp [v]
  have hv0 : v 0 = x₀ := by simp [v]
  have hK' := hK.translate hv
  have hI := hK.isCapII h1 hθ hκ1.le
  set K' := (· + v) '' K
  have hne := hK.nonempty
  -- the corner of the translate
  have hq : ∀ t ∈ Icc 0 κ, qII K' θ t = qII K θ t + v := fun t ht =>
    qII_translate hs hne (hK.bdd ht).1 (hK.bdd ht).2 v
  have hκmem : κ ∈ Icc 0 κ := ⟨hκ0.le, le_rfl⟩
  -- the first integral
  have hX : (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K' h) =
      (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h) + x₀ := by
    have hii : IntervalIntegrable (xK K) volume (-(1 / 2)) (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
        (Crossings.integrableOn_xK hI hθ hK.fullHeight)
    rw [integral_congr (g := fun h => xK K h + x₀) fun h hh =>
      xK_translate h0 h1 hκ0 hκ1 hK x₀ (by rwa [uIcc_of_le (by norm_num)] at hh),
      intervalIntegral.integral_add hii intervalIntegrable_const, intervalIntegral.integral_const]
    simp; ring
  -- Lipschitz corners on `[0, ϰ]`
  have hL1 : Concavity.LipI κ fun t => qII K θ t 1 := by
    obtain ⟨L, hL⟩ := Crossings.lip_q1 h0 h1 hI hK.fullHeight
    exact ⟨L, hL.mono (Icc_subset_Icc le_rfl hκ1.le)⟩
  have hL0 : Concavity.LipI κ fun t => qII K θ t 0 := by
    obtain ⟨L, hL⟩ := Crossings.lip_q0 h0 h1 hI hK.fullHeight
    exact ⟨L, hL.mono (Icc_subset_Icc le_rfl hκ1.le)⟩
  -- the second integral
  have hD : ∀ t ∈ Ioo 0 κ, deriv (fun t => qII K' θ t 1) t = deriv (fun t => qII K θ t 1) t := by
    intro t ht
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    rw [hq s (Ioo_subset_Icc_self hs')]
    simp [hv]
  have hJ : (∫ t in (0 : ℝ)..κ, qII K' θ t 0 * deriv (fun t => qII K' θ t 1) t) =
      (∫ t in (0 : ℝ)..κ, qII K θ t 0 * deriv (fun t => qII K θ t 1) t) +
        x₀ * (qII K θ κ 1 - qII K θ 0 1) := by
    rw [Concavity.integral_congr_ioo hκ0.le (g := fun t => qII K θ t 0 *
      deriv (fun t => qII K θ t 1) t + x₀ * deriv (fun t => qII K θ t 1) t)
      (Eventually.of_forall fun t ht => by
        rw [hD t ht, hq t (Ioo_subset_Icc_self ht)]; simp [hv0]; ring)]
    rw [intervalIntegral.integral_add
      (Concavity.BM.ii hκ0.le ((Concavity.BM.of_lip hL0).mul (Concavity.BM.deriv hL1)))
      (Concavity.BM.ii hκ0.le ((Concavity.BM.deriv hL1).const_mul x₀)),
      intervalIntegral.integral_const_mul,
      (hL1.ac hκ0.le).integral_deriv_eq_sub]
  -- the slide
  have hP : PminusK K' θ κ 0 = PminusK K θ κ 0 + x₀ := by
    simp only [PminusK]
    rw [dataA_translate hne (hK.bdd hκmem).1, inner_eq, e1_zero, e1_one]
    simp [v]
    field_simp
    ring
  have hqκ := hq κ hκmem
  have hq0 := qII_zero_one hs hc hK.subset hK.fullHeight
  simp only [QK]
  rw [hX, hJ, hP, hqκ]
  simp only [PiLp.add_apply, hv, hv0, add_zero]
  rw [hq0]
  ring

end Translate

/-- The translation invariance of `Q_ϰ` (the named statement `QKTranslate`). -/
theorem qKTranslate : QKTranslate := fun _ h0 h1 _ hκ0 hκ1 _ hK x₀ =>
  QK_translate h0 h1 hκ0 hκ1 hK x₀

/-- **Theorem 18.1.1(a)** from Theorems 18.3.4 and 18.5.2. -/
theorem thm1811a_of' (h1834 : Thm1834) (h1852 : Thm1852) : Thm1811a :=
  thm1811a_of h1834 h1852 qKTranslate

end AngledSofa.Obtuse
