import SofaProof.Teardrop.Main
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pattern II: concavity of the quadratic form `Ψ` for a full turn (Section 17.7)

We work with Lipschitz curves on `[0, γ]`, `γ = π − θ`, written as pairs of real functions.
This replaces the Sobolev space `W^{1,2}` of the paper (see `docs/PART3_PLAN.md`, §5.3): every
curve that occurs in Theorem 17.8.1 is Lipschitz.

## Main results

* `dirichlet`: the Dirichlet (Wirtinger) inequality `π² ∫ p² ≤ L² ∫ p'²` for Lipschitz `p`
  vanishing at both ends of `[0, L]`.
* `closed_curves`: **Lemma 17.7.1** for Lipschitz `η` vanishing at both ends (in the strict
  form used for the equality case).
* `psi_nonpos`, `psi_eq_zero`: **Theorem 17.7.3** for the full turn: `Ψ(y) ≤ 0` on
  `𝒴 = {y : y₂(0) = y₂(γ) = 0}`, with equality only for the constant curves `(x₀, 0)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Concavity

open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped NNReal

/-! ## Lipschitz functions on an interval -/

/-- `f` is Lipschitz on `[0, L]`. -/
def LipI (L : ℝ) (f : ℝ → ℝ) : Prop := ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 L)

namespace LipI

variable {L : ℝ} {f g : ℝ → ℝ}

theorem const (L c : ℝ) : LipI L fun _ => c := ⟨0, (LipschitzWith.const c).lipschitzOnWith⟩

theorem add (hf : LipI L f) (hg : LipI L g) : LipI L fun t => f t + g t := by
  obtain ⟨K, hK⟩ := hf; obtain ⟨K', hK'⟩ := hg; exact ⟨_, hK.add hK'⟩

theorem neg (hf : LipI L f) : LipI L fun t => -f t := by
  obtain ⟨K, hK⟩ := hf; exact ⟨_, hK.neg⟩

theorem sub (hf : LipI L f) (hg : LipI L g) : LipI L fun t => f t - g t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem continuousOn (hf : LipI L f) : ContinuousOn f (Icc 0 L) := by
  obtain ⟨K, hK⟩ := hf; exact hK.continuousOn

theorem bdd (hf : LipI L f) : ∃ M, ∀ t ∈ Icc 0 L, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun t ht => by simpa [Real.norm_eq_abs] using hM t ht⟩

theorem mul (hf : LipI L f) (hg : LipI L g) : LipI L fun t => f t * g t := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨M', hM'⟩ := hg.bdd
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hg
  refine ⟨Real.toNNReal (|M| * K' + |M'| * K), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h1 := hK.dist_le_mul x hx y hy
  have h2 := hK'.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  have hd := dist_nonneg (x := x) (y := y)
  have hMx : |f x| ≤ |M| := (hM x hx).trans (le_abs_self M)
  have hMy : |g y| ≤ |M'| := (hM' y hy).trans (le_abs_self M')
  calc |f x * (g x - g y) + g y * (f x - f y)|
      ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |M| * (K' * dist x y) + |M'| * (K * dist x y) := by
        gcongr
    _ = (|M| * K' + |M'| * K) * dist x y := by ring
    _ ≤ _ := by
        gcongr
        exact Real.le_coe_toNNReal _

theorem const_mul (c : ℝ) (hf : LipI L f) : LipI L fun t => c * f t := (const L c).mul hf

theorem of_contDiff (hf : ContDiff ℝ 1 f) : LipI L f := by
  obtain ⟨K, hK⟩ := (hf.contDiffOn (s := Icc 0 L)).exists_lipschitzOnWith (by norm_num)
    (convex_Icc 0 L) isCompact_Icc
  exact ⟨K, hK⟩

theorem of_contDiffOn (hf : ContDiffOn ℝ 1 f (Icc 0 L)) : LipI L f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 L) isCompact_Icc
  exact ⟨K, hK⟩

theorem aesm (hf : LipI L f) : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)) :=
  (hf.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo

theorem ac (hL : 0 ≤ L) (hf : LipI L f) : AbsolutelyContinuousOnInterval f 0 L := by
  obtain ⟨K, hK⟩ := hf
  exact LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hL])

theorem ae_diff (hL : 0 ≤ L) (hf : LipI L f) :
    ∀ᵐ t, t ∈ Ioo 0 L → DifferentiableAt ℝ f t := by
  filter_upwards [(hf.ac hL).ae_differentiableAt] with t ht ht'
  exact ht (by rw [uIcc_of_le hL]; exact Ioo_subset_Icc_self ht')

theorem deriv_bdd (hf : LipI L f) : ∃ M, ∀ t ∈ Ioo 0 L, |deriv f t| ≤ M := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨K, fun t ht => by
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK⟩

end LipI

/-- A measurable function bounded on `(0, L)` is integrable on `[0, L]`. -/
theorem ii_of_bdd {L : ℝ} (hL : 0 ≤ L) {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioo 0 L)))
    {M : ℝ} (hM : ∀ t ∈ Ioo 0 L, |F t| ≤ M) : IntervalIntegrable F volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
  refine IntegrableOn.of_bound measure_Ioo_lt_top hF M ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ fun t ht => by simpa [Real.norm_eq_abs] using hM t ht

/-- The fundamental theorem of calculus for a Lipschitz function with a given a.e. derivative. -/
theorem ftc {L : ℝ} (hL : 0 ≤ L) {G g : ℝ → ℝ} (hG : LipI L G)
    (hd : ∀ᵐ t, t ∈ Ioo 0 L → HasDerivAt G (g t) t) :
    ∫ t in (0 : ℝ)..L, g t = G L - G 0 := by
  rw [← (hG.ac hL).integral_deriv_eq_sub]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ L := Measure.ae_ne volume L
  filter_upwards [hd, hne] with t ht htL ht'
  rw [uIoc_of_le hL] at ht'
  exact ((ht ⟨ht'.1, lt_of_le_of_ne ht'.2 htL⟩).deriv).symm


theorem aesm_deriv (L : ℝ) (f : ℝ → ℝ) :
    AEStronglyMeasurable (deriv f) (volume.restrict (Ioo 0 L)) :=
  (measurable_deriv f).aestronglyMeasurable

/-! ## The Dirichlet inequality -/

/-- The Dirichlet inequality on `[0, L]` with the constant `(L + 2δ)²/π²`: the weight
`φ = ω cot(ω(t + δ))`, `ω = π/(L + 2δ)`, is smooth on `[0, L]`, and `φ' = −ω² − φ²`. -/
theorem dirichlet_delta {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {p : ℝ → ℝ} (hp : LipI L p)
    (h0 : p 0 = 0) (h1 : p L = 0) :
    π ^ 2 * ∫ t in (0 : ℝ)..L, p t ^ 2 ≤ (L + 2 * δ) ^ 2 * ∫ t in (0 : ℝ)..L, deriv p t ^ 2 := by
  have hLδ : 0 < L + 2 * δ := by linarith
  set ω := π / (L + 2 * δ) with hω
  have hω0 : 0 < ω := div_pos pi_pos hLδ
  have hωL : ω * (L + 2 * δ) = π := by rw [hω]; field_simp
  clear_value ω
  have hsin : ∀ t ∈ Icc 0 L, 0 < sin (ω * (t + δ)) := fun t ht => by
    apply sin_pos_of_pos_of_lt_pi
    · have := ht.1; positivity
    · nlinarith [ht.2]
  set φ : ℝ → ℝ := fun t => ω * cos (ω * (t + δ)) / sin (ω * (t + δ)) with hφ
  have hlin : ∀ t, HasDerivAt (fun t => ω * (t + δ)) ω t := fun t => by
    simpa using ((hasDerivAt_id t).add_const δ).const_mul ω
  have hφd : ∀ t ∈ Icc 0 L, HasDerivAt φ (-(ω ^ 2 + φ t ^ 2)) t := fun t ht => by
    have hs := (hsin t ht).ne'
    have h := (((hlin t).cos).const_mul ω).div (hlin t).sin hs
    refine h.congr_deriv ?_
    simp only [hφ]
    field_simp
    ring
  have hφc : ContDiffOn ℝ 1 φ (Icc 0 L) := by
    refine ContDiffOn.div (by fun_prop) (by fun_prop) fun t ht => (hsin t ht).ne'
  have hφL : LipI L φ := LipI.of_contDiffOn hφc
  have hp2 : LipI L fun t => p t * p t := hp.mul hp
  set G : ℝ → ℝ := fun t => φ t * (p t * p t) with hG
  have hGL : LipI L G := hφL.mul hp2
  set g : ℝ → ℝ := fun t => -(ω ^ 2 + φ t ^ 2) * (p t * p t) + φ t * (2 * p t * deriv p t)
    with hg
  have hgd : ∀ᵐ t, t ∈ Ioo 0 L → HasDerivAt G (g t) t := by
    filter_upwards [hp.ae_diff hL.le] with t ht ht'
    have hpd := (ht ht').hasDerivAt
    refine ((hφd t (Ioo_subset_Icc_self ht')).mul (hpd.mul hpd)).congr_deriv ?_
    simp only [hg, Pi.mul_apply]; ring
  have hint : ∫ t in (0 : ℝ)..L, g t = 0 := by
    rw [ftc hL.le hGL hgd]; simp [hG, h0, h1]
  -- integrability
  obtain ⟨Mp, hMp⟩ := hp.bdd
  obtain ⟨Md, hMd⟩ := hp.deriv_bdd
  obtain ⟨Mφ, hMφ⟩ := hφL.bdd
  have iP : IntervalIntegrable (fun t => p t ^ 2) volume 0 L :=
    ii_of_bdd hL.le (hp.aesm.pow 2) (M := Mp ^ 2) fun t ht => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMp t (Ioo_subset_Icc_self ht)) 2
  have iD : IntervalIntegrable (fun t => deriv p t ^ 2) volume 0 L :=
    ii_of_bdd hL.le ((aesm_deriv L p).pow 2) (M := Md ^ 2) fun t ht => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMd t ht) 2
  have iG : IntervalIntegrable g volume 0 L := by
    refine ii_of_bdd hL.le ?_ (M := (ω ^ 2 + Mφ ^ 2) * Mp ^ 2 + Mφ * (2 * Mp * Md)) fun t ht => ?_
    · exact (((hφL.aesm.pow 2).const_add _).neg.mul (hp.aesm.mul hp.aesm)).add
        (hφL.aesm.mul ((hp.aesm.const_mul 2).mul (aesm_deriv L p)))
    · have a1 := hMp t (Ioo_subset_Icc_self ht)
      have a2 := hMd t ht
      have a3 := hMφ t (Ioo_subset_Icc_self ht)
      simp only [hg]
      have b1 : |p t * p t| ≤ Mp ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul a1 a1 (abs_nonneg _) ((abs_nonneg _).trans a1)
      have b2 : |ω ^ 2 + φ t ^ 2| ≤ ω ^ 2 + Mφ ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have := sq_le_sq' (abs_le.1 a3).1 (abs_le.1 a3).2
        linarith
      have b3 : |φ t * (2 * p t * deriv p t)| ≤ Mφ * (2 * Mp * Md) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        have hMp0 : 0 ≤ Mp := (abs_nonneg _).trans a1
        have hMd0 : 0 ≤ Md := (abs_nonneg _).trans a2
        have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans a3
        gcongr
      calc _ ≤ |-(ω ^ 2 + φ t ^ 2) * (p t * p t)| + |φ t * (2 * p t * deriv p t)| :=
            abs_add_le _ _
        _ ≤ _ := by
            rw [abs_mul, abs_neg]
            gcongr
  have iS : IntervalIntegrable (fun t => (deriv p t - φ t * p t) ^ 2) volume 0 L := by
    have e : (fun t => (deriv p t - φ t * p t) ^ 2) =
        fun t => deriv p t ^ 2 - ω ^ 2 * p t ^ 2 - g t := by
      funext t; simp only [hg]; ring
    rw [e]
    exact (iD.sub (iP.const_mul _)).sub iG
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..L, (deriv p t - φ t * p t) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun t _ => sq_nonneg _
  have hsplit : ∫ t in (0 : ℝ)..L, (deriv p t - φ t * p t) ^ 2 =
      (∫ t in (0 : ℝ)..L, deriv p t ^ 2) - ω ^ 2 * ∫ t in (0 : ℝ)..L, p t ^ 2 := by
    have e : (fun t => (deriv p t - φ t * p t) ^ 2) =
        fun t => deriv p t ^ 2 - ω ^ 2 * p t ^ 2 - g t := by
      funext t; simp only [hg]; ring
    rw [e, integral_sub (iD.sub (iP.const_mul _)) iG, integral_sub iD (iP.const_mul _),
      intervalIntegral.integral_const_mul, hint, sub_zero]
  rw [hsplit] at hpos
  have hω2 : ω ^ 2 * (L + 2 * δ) ^ 2 = π ^ 2 := by rw [← hωL]; ring
  have key := mul_le_mul_of_nonneg_left hpos (sq_nonneg (L + 2 * δ))
  have e : (L + 2 * δ) ^ 2 * ((∫ t in (0 : ℝ)..L, deriv p t ^ 2) -
      ω ^ 2 * ∫ t in (0 : ℝ)..L, p t ^ 2) = (L + 2 * δ) ^ 2 * (∫ t in (0 : ℝ)..L, deriv p t ^ 2) -
      π ^ 2 * ∫ t in (0 : ℝ)..L, p t ^ 2 := by rw [← hω2]; ring
  rw [e, mul_zero] at key
  linarith

/-- **The Dirichlet inequality** (Wirtinger's inequality for functions vanishing at both ends):
`π² ∫_0^L p² ≤ L² ∫_0^L p'²` for Lipschitz `p` with `p(0) = p(L) = 0`. -/
theorem dirichlet {L : ℝ} (hL : 0 < L) {p : ℝ → ℝ} (hp : LipI L p) (h0 : p 0 = 0)
    (h1 : p L = 0) :
    π ^ 2 * ∫ t in (0 : ℝ)..L, p t ^ 2 ≤ L ^ 2 * ∫ t in (0 : ℝ)..L, deriv p t ^ 2 := by
  set Y := ∫ t in (0 : ℝ)..L, deriv p t ^ 2
  have ht : Tendsto (fun δ : ℝ => (L + 2 * δ) ^ 2 * Y) (𝓝[>] 0) (𝓝 (L ^ 2 * Y)) := by
    have hc : Continuous fun δ : ℝ => (L + 2 * δ) ^ 2 * Y := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with δ hδ
  exact dirichlet_delta hL hδ hp h0 h1


/-! ## Bounded measurable functions on `(0, L)` -/

/-- `F` is a.e.-strongly measurable and bounded on `(0, L)`. -/
def BM (L : ℝ) (F : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable F (volume.restrict (Ioo 0 L)) ∧ ∃ M, ∀ t ∈ Ioo 0 L, |F t| ≤ M

namespace BM

variable {L : ℝ} {F G : ℝ → ℝ}

theorem ii (hL : 0 ≤ L) (hF : BM L F) : IntervalIntegrable F volume 0 L :=
  let ⟨h, _, hM⟩ := hF; ii_of_bdd hL h hM

theorem add (hF : BM L F) (hG : BM L G) : BM L fun t => F t + G t := by
  obtain ⟨h, M, hM⟩ := hF; obtain ⟨h', M', hM'⟩ := hG
  exact ⟨h.add h', M + M', fun t ht => (abs_add_le _ _).trans (add_le_add (hM t ht) (hM' t ht))⟩

theorem neg (hF : BM L F) : BM L fun t => -F t := by
  obtain ⟨h, M, hM⟩ := hF
  exact ⟨h.neg, M, fun t ht => by rw [abs_neg]; exact hM t ht⟩

theorem sub (hF : BM L F) (hG : BM L G) : BM L fun t => F t - G t := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem mul (hF : BM L F) (hG : BM L G) : BM L fun t => F t * G t := by
  obtain ⟨h, M, hM⟩ := hF; obtain ⟨h', M', hM'⟩ := hG
  refine ⟨h.mul h', M * M', fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM t ht) (hM' t ht) (abs_nonneg _) ((abs_nonneg _).trans (hM t ht))

theorem const (L c : ℝ) : BM L fun _ => c :=
  ⟨aestronglyMeasurable_const, |c|, fun _ _ => le_rfl⟩

theorem const_mul (c : ℝ) (hF : BM L F) : BM L fun t => c * F t := (const L c).mul hF

theorem pow (hF : BM L F) (n : ℕ) : BM L fun t => F t ^ n := by
  induction n with
  | zero => simpa using const L 1
  | succ n ih => simpa [pow_succ] using ih.mul hF

theorem of_lip (hF : LipI L F) : BM L F := by
  obtain ⟨M, hM⟩ := hF.bdd
  exact ⟨hF.aesm, M, fun t ht => hM t (Ioo_subset_Icc_self ht)⟩

theorem deriv (hF : LipI L F) : BM L (deriv F) := by
  obtain ⟨M, hM⟩ := hF.deriv_bdd
  exact ⟨aesm_deriv L F, M, hM⟩

theorem of_continuous (hF : Continuous F) : BM L F := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨hF.aestronglyMeasurable, M, fun t ht => by
    simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht)⟩

end BM


theorem eq_zero_of_integral_sq {L : ℝ} (hL : 0 < L) {P : ℝ → ℝ} (hP : LipI L P) (h0 : P 0 = 0)
    (h1 : P L = 0) (hI : ∫ t in (0 : ℝ)..L, P t ^ 2 ≤ 0) : ∀ t ∈ Icc 0 L, P t = 0 := by
  have hii : IntervalIntegrable (fun t => P t ^ 2) volume 0 L := ((BM.of_lip hP).pow 2).ii hL.le
  have hz : ∫ t in (0 : ℝ)..L, P t ^ 2 = 0 :=
    le_antisymm hI (intervalIntegral.integral_nonneg hL.le fun t _ => sq_nonneg _)
  rw [integral_eq_zero_iff_of_le_of_nonneg_ae hL.le (ae_of_all _ fun t => sq_nonneg (P t)) hii]
    at hz
  have hz' := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hz
  have heq := Measure.eqOn_open_of_ae_eq hz' isOpen_Ioo
    ((hP.continuousOn.mono Ioo_subset_Icc_self).pow 2) continuousOn_const
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, h0]
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h', h1]
  have := heq ⟨h, h'⟩
  simpa using this

/-- Integrals over `[0, L]` agree if the integrands agree a.e. on `(0, L)`. -/
theorem integral_congr_ioo {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (h : ∀ᵐ t, t ∈ Ioo 0 L → f t = g t) :
    ∫ t in (0 : ℝ)..L, f t = ∫ t in (0 : ℝ)..L, g t := by
  refine integral_congr_ae ?_
  filter_upwards [h, Measure.ae_ne volume L] with t ht htL ht'
  rw [uIoc_of_le hL] at ht'
  exact ht ⟨ht'.1, lt_of_le_of_ne ht'.2 htL⟩

/-! ## Lemma 17.7.1 -/

/-- `sin²(γ/2) ≥ 2(γ/π)²` for `0 ≤ γ ≤ π/2` (the chord bound for `sin` on `[0, π/4]`). -/
theorem sin_sq_half_ge {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) :
    2 * (γ / π) ^ 2 ≤ sin (γ / 2) ^ 2 := by
  have hpi := pi_pos
  set b := 2 * γ / π with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one hpi]; linarith
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hpi.le⟩)
    (show π / 4 ∈ Icc 0 π from ⟨by positivity, by linarith⟩) (show 0 ≤ 1 - b by linarith) hb0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
  have e : b * (π / 4) = γ / 2 := by rw [hb]; field_simp; ring
  rw [e, sin_pi_div_four] at hc
  have hs : 0 ≤ b * (√2 / 2) := by positivity
  have h2 : (b * (√2 / 2)) ^ 2 = 2 * (γ / π) ^ 2 := by
    rw [mul_pow, div_pow (√2), sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hb]; field_simp
  rw [← h2]
  exact pow_le_pow_left₀ hs hc 2

/-- `cos²(γ/2) ≥ 1/2` for `0 ≤ γ ≤ π/2`. -/
theorem cos_sq_half_ge {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) : 1 / 2 ≤ cos (γ / 2) ^ 2 := by
  rw [cos_sq, show 2 * (γ / 2) = γ by ring]
  have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩ (x := γ)
  linarith


/-- **Lemma 17.7.1** (closed curves) for Lipschitz `η` vanishing at both ends of `[0, γ]`,
`0 < γ < π/2`, in the strict form used for the equality case:
`(3/2) ∫ η × η' − ½ ∫ [(e₁ · η')² + (e₂ · η')²] ≤ 0`, with equality only for `η = 0`. Here
`e₁(t) = (sin(γ − t), cos(γ − t))` and `e₂(t) = (sin t, −cos t)`.

As in the paper, write `η = p m + r n` in the frame `m = u_{t − γ/2}`, `n = u_{t − γ/2 + π/2}`
of the moving bisector. The integrand becomes `S(p' − r)² + C(r' + p)² − (3/2)(p r' − r p' + p² + r²)`
with `S = sin²(γ/2)`, `C = cos²(γ/2)`; after `∫ p' r = −∫ p r'` and `p r' ≤ p² + r'²/4`, the
Dirichlet inequality and `S ≥ 2(γ/π)²`, `C ≥ 1/2` bound it below by a positive combination of
`∫ p'²` and `∫ r'²`. (The paper uses the periodic Wirtinger inequality for the mixed term and
obtains the gap `½ ∫ |η|²`; only strict negativity is needed here.) -/
theorem closed_curves {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < π / 2) {η1 η2 : ℝ → ℝ}
    (h1 : LipI γ η1) (h2 : LipI γ η2) (a1 : η1 0 = 0) (a2 : η2 0 = 0) (b1 : η1 γ = 0)
    (b2 : η2 γ = 0) :
    (3 / 2) * (∫ t in (0 : ℝ)..γ, (η1 t * deriv η2 t - η2 t * deriv η1 t)) -
        (1 / 2) * (∫ t in (0 : ℝ)..γ, ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
          (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) ≤ 0 ∧
    ((3 / 2) * (∫ t in (0 : ℝ)..γ, (η1 t * deriv η2 t - η2 t * deriv η1 t)) -
        (1 / 2) * (∫ t in (0 : ℝ)..γ, ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
          (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) = 0 →
      ∀ t ∈ Icc 0 γ, η1 t = 0 ∧ η2 t = 0) := by
  have hγ := hγ0.le
  have hpi := pi_pos
  set P : ℝ → ℝ := fun t => η1 t * cos (t - γ / 2) + η2 t * sin (t - γ / 2) with hPdef
  set R : ℝ → ℝ := fun t => -(η1 t * sin (t - γ / 2)) + η2 t * cos (t - γ / 2) with hRdef
  have lc : LipI γ (fun t => cos (t - γ / 2)) := LipI.of_contDiff (by fun_prop)
  have ls : LipI γ (fun t => sin (t - γ / 2)) := LipI.of_contDiff (by fun_prop)
  have hP : LipI γ P := (h1.mul lc).add (h2.mul ls)
  have hR : LipI γ R := (h1.mul ls).neg.add (h2.mul lc)
  have hP0 : P 0 = 0 := by simp [hPdef, a1, a2]
  have hR0 : R 0 = 0 := by simp [hRdef, a1, a2]
  have hPγ : P γ = 0 := by simp [hPdef, b1, b2]
  have hRγ : R γ = 0 := by simp [hRdef, b1, b2]
  have hψ : ∀ t, HasDerivAt (fun t => t - γ / 2) 1 t := fun t => (hasDerivAt_id t).sub_const _
  -- derivatives of `p` and `r` where `η` is differentiable
  have hdP : ∀ t, DifferentiableAt ℝ η1 t → DifferentiableAt ℝ η2 t →
      HasDerivAt P ((deriv η1 t * cos (t - γ / 2) + deriv η2 t * sin (t - γ / 2)) + R t) t := by
    intro t d1 d2
    have h := (d1.hasDerivAt.mul ((hψ t).cos)).add (d2.hasDerivAt.mul ((hψ t).sin))
    refine h.congr_deriv ?_
    simp only [hRdef]; ring
  have hdR : ∀ t, DifferentiableAt ℝ η1 t → DifferentiableAt ℝ η2 t →
      HasDerivAt R ((-(deriv η1 t * sin (t - γ / 2)) + deriv η2 t * cos (t - γ / 2)) - P t) t := by
    intro t d1 d2
    have h := (d1.hasDerivAt.mul ((hψ t).sin)).neg.add (d2.hasDerivAt.mul ((hψ t).cos))
    refine h.congr_deriv ?_
    simp only [hPdef]; ring
  set S := sin (γ / 2) ^ 2 with hS
  set C := cos (γ / 2) ^ 2 with hC
  have hSC : S + C = 1 := sin_sq_add_cos_sq _
  set k := 2 * S - 3 / 2 with hk
  -- the integrand in the moving frame
  set F : ℝ → ℝ := fun t => (3 / 2) * (η1 t * deriv η2 t - η2 t * deriv η1 t) -
    (1 / 2) * ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
      (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2) with hF
  set W : ℝ → ℝ := fun t => S * deriv P t ^ 2 + C * deriv R t ^ 2 - (1 / 2 + S) * P t ^ 2 -
    (1 / 2 + C) * R t ^ 2 - P t * deriv R t with hW
  set D : ℝ → ℝ := fun t => deriv P t * R t + P t * deriv R t with hD
  have hFW : ∀ᵐ t, t ∈ Ioo 0 γ → F t = -W t + k * D t := by
    filter_upwards [h1.ae_diff hγ, h2.ae_diff hγ] with t d1 d2 ht
    have eP := (hdP t (d1 ht) (d2 ht)).deriv
    have eR := (hdR t (d1 ht) (d2 ht)).deriv
    simp only [hF, hW, hD, eP, eR, hk]
    have e1 : sin (γ - t) = sin (γ / 2) * cos (t - γ / 2) - cos (γ / 2) * sin (t - γ / 2) := by
      rw [show γ - t = γ / 2 - (t - γ / 2) by ring, sin_sub]
    have e2 : cos (γ - t) = cos (γ / 2) * cos (t - γ / 2) + sin (γ / 2) * sin (t - γ / 2) := by
      rw [show γ - t = γ / 2 - (t - γ / 2) by ring, cos_sub]
    have e3 : sin t = sin (t - γ / 2) * cos (γ / 2) + cos (t - γ / 2) * sin (γ / 2) := by
      rw [← sin_add]; ring_nf
    have e4 : cos t = cos (t - γ / 2) * cos (γ / 2) - sin (t - γ / 2) * sin (γ / 2) := by
      rw [← cos_add]; ring_nf
    rw [e1, e2, e3, e4]
    simp only [hPdef, hRdef, hS, hC]
    have py := sin_sq_add_cos_sq (t - γ / 2)
    have pg := sin_sq_add_cos_sq (γ / 2)
    linear_combination (-(3 / 2) * (η1 t * deriv η2 t - η2 t * deriv η1 t)) * py +
      ((η1 t * cos (t - γ / 2) + η2 t * sin (t - γ / 2)) ^ 2 -
        (-(η1 t * sin (t - γ / 2)) + η2 t * cos (t - γ / 2)) ^ 2 -
        2 * (η1 t * cos (t - γ / 2) + η2 t * sin (t - γ / 2)) *
          (-(deriv η1 t * sin (t - γ / 2)) + deriv η2 t * cos (t - γ / 2))) * pg
  -- integrability
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM γ f := fun f hf => BM.of_continuous hf
  have bA : BM γ fun t => η1 t * deriv η2 t - η2 t * deriv η1 t :=
    ((BM.of_lip h1).mul (BM.deriv h2)).sub ((BM.of_lip h2).mul (BM.deriv h1))
  have bK : BM γ fun t => (deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
      (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2 :=
    ((((BM.deriv h1).mul (bc _ (by fun_prop))).add
      ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2).add
      ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2)
  have bP := BM.of_lip hP
  have bR := BM.of_lip hR
  have bP' := BM.deriv hP
  have bR' := BM.deriv hR
  have bW : BM γ W :=
    (((((bP'.pow 2).const_mul S).add ((bR'.pow 2).const_mul C)).sub
      ((bP.pow 2).const_mul _)).sub ((bR.pow 2).const_mul _)).sub (bP.mul bR')
  have bD : BM γ D := (bP'.mul bR).add (bP.mul bR')
  have eF : (3 / 2) * (∫ t in (0 : ℝ)..γ, (η1 t * deriv η2 t - η2 t * deriv η1 t)) -
      (1 / 2) * (∫ t in (0 : ℝ)..γ, ((deriv η1 t * sin (γ - t) + deriv η2 t * cos (γ - t)) ^ 2 +
        (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) = ∫ t in (0 : ℝ)..γ, F t := by
    rw [hF, intervalIntegral.integral_sub ((bA.ii hγ).const_mul _) ((bK.ii hγ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hD0 : ∫ t in (0 : ℝ)..γ, D t = 0 := by
    have hd : ∀ᵐ t, t ∈ Ioo 0 γ → HasDerivAt (fun t => P t * R t) (D t) t := by
      filter_upwards [h1.ae_diff hγ, h2.ae_diff hγ] with t d1 d2 ht
      have eP := hdP t (d1 ht) (d2 ht)
      have eR := hdR t (d1 ht) (d2 ht)
      have := eP.mul eR
      rwa [← eP.deriv, ← eR.deriv] at this
    rw [ftc hγ (hP.mul hR) hd]
    simp [hP0, hRγ]
  have eFW : ∫ t in (0 : ℝ)..γ, F t = -(∫ t in (0 : ℝ)..γ, W t) := by
    rw [integral_congr_ioo hγ hFW, intervalIntegral.integral_add (f := fun t => -W t)
      (g := fun t => k * D t) (bW.ii hγ).neg ((bD.ii hγ).const_mul _),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      hD0, mul_zero, add_zero]
  -- the lower bound for `W`
  set X := ∫ t in (0 : ℝ)..γ, deriv P t ^ 2 with hX
  set Y := ∫ t in (0 : ℝ)..γ, deriv R t ^ 2 with hY
  set IP := ∫ t in (0 : ℝ)..γ, P t ^ 2 with hIP
  set IR := ∫ t in (0 : ℝ)..γ, R t ^ 2 with hIR
  have hWlow : S * X + (C - 1 / 4) * Y - (3 / 2 + S) * IP - (1 / 2 + C) * IR ≤
      ∫ t in (0 : ℝ)..γ, W t := by
    have e : S * X + (C - 1 / 4) * Y - (3 / 2 + S) * IP - (1 / 2 + C) * IR =
        ∫ t in (0 : ℝ)..γ, (S * deriv P t ^ 2 + (C - 1 / 4) * deriv R t ^ 2 -
          (3 / 2 + S) * P t ^ 2 - (1 / 2 + C) * R t ^ 2) := by
      rw [intervalIntegral.integral_sub _ (((bR.pow 2).const_mul _).ii hγ),
        intervalIntegral.integral_sub _ (((bP.pow 2).const_mul _).ii hγ),
        intervalIntegral.integral_add (((bP'.pow 2).const_mul _).ii hγ)
          (((bR'.pow 2).const_mul _).ii hγ)]
      · simp only [intervalIntegral.integral_const_mul, hX, hY, hIP, hIR]
      · exact (((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).ii hγ
      · exact ((((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).sub
          ((bP.pow 2).const_mul _)).ii hγ
    rw [e]
    refine intervalIntegral.integral_mono_on hγ ?_ (bW.ii hγ) fun t _ => ?_
    · exact (((((bP'.pow 2).const_mul _).add ((bR'.pow 2).const_mul _)).sub
          ((bP.pow 2).const_mul _)).sub ((bR.pow 2).const_mul _)).ii hγ
    · simp only [hW]
      nlinarith [sq_nonneg (P t - deriv R t / 2)]
  -- the Dirichlet inequality and the constants
  have dP := dirichlet hγ0 hP hP0 hPγ
  have dR := dirichlet hγ0 hR hR0 hRγ
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hγ fun t _ => sq_nonneg _
  have hY0 : 0 ≤ Y := intervalIntegral.integral_nonneg hγ fun t _ => sq_nonneg _
  have hSu := sin_sq_half_ge hγ hγ1.le
  have hCu := cos_sq_half_ge hγ hγ1.le
  set u := (γ / π) ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 / 4 := by
    have h2 : γ / π < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
    calc u = (γ / π) ^ 2 := rfl
      _ < (1 / 2) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      _ = 1 / 4 := by norm_num
  have hIPu : IP ≤ u * X := by
    rw [hu, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hIRu : IR ≤ u * Y := by
    rw [hu, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hα : 0 < S - (3 / 2 + S) * u := by
    linarith [mul_nonneg (sub_nonneg.2 hSu) (by linarith : (0 : ℝ) ≤ 1 - u),
      mul_pos hu0 (by linarith : (0 : ℝ) < 1 / 2 - 2 * u)]
  have hβ : 0 < C - 1 / 4 - (1 / 2 + C) * u := by
    linarith [mul_nonneg (sub_nonneg.2 hCu) (by linarith : (0 : ℝ) ≤ 1 - u)]
  have hS0 : 0 ≤ S := by positivity
  have hC0 : 0 ≤ C := by positivity
  have key : ∫ t in (0 : ℝ)..γ, F t ≤
      -((S - (3 / 2 + S) * u) * X + (C - 1 / 4 - (1 / 2 + C) * u) * Y) := by
    rw [eFW]
    linarith [mul_le_mul_of_nonneg_left hIPu (by linarith : (0 : ℝ) ≤ 3 / 2 + S),
      mul_le_mul_of_nonneg_left hIRu (by linarith : (0 : ℝ) ≤ 1 / 2 + C)]
  have m1 := mul_nonneg hα.le hX0
  have m2 := mul_nonneg hβ.le hY0
  rw [eF]
  refine ⟨key.trans (by linarith), fun h0 t ht => ?_⟩
  rw [h0] at key
  have hX' : X ≤ 0 := by
    by_contra hx; rw [not_le] at hx; linarith [mul_pos hα hx]
  have hY' : Y ≤ 0 := by
    by_contra hy; rw [not_le] at hy; linarith [mul_pos hβ hy]
  have hpi2 : 0 < π ^ 2 := by positivity
  have hPz := eq_zero_of_integral_sq hγ0 hP hP0 hPγ (by
    have := dP.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) hX')
    by_contra hc; rw [not_le] at hc; linarith [mul_pos hpi2 hc])
  have hRz := eq_zero_of_integral_sq hγ0 hR hR0 hRγ (by
    have := dR.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) hY')
    by_contra hc; rw [not_le] at hc; linarith [mul_pos hpi2 hc])
  have p0 := hPz t ht
  have r0 := hRz t ht
  have py := sin_sq_add_cos_sq (t - γ / 2)
  simp only [hPdef, hRdef] at p0 r0
  constructor
  · linear_combination (-(η1 t)) * py + cos (t - γ / 2) * p0 - sin (t - γ / 2) * r0
  · linear_combination (-(η2 t)) * py + sin (t - γ / 2) * p0 + cos (t - γ / 2) * r0


/-! ## The functional `Ψ` and the stationary curve -/

/-- **The quadratic form** `Ψ` of (17.16) on Lipschitz curves `y = (y₁, y₂)` on `[0, γ]`,
`γ = π − θ`, with `e₁ · y' = y₁' sin(θ + t) − y₂' cos(θ + t)`, `e₂ · y' = y₁' sin t − y₂' cos t`:
`Ψ(y) = (3/2) ∫ y × y' − ½ ∫ [(e₁ · y')² + (e₂ · y')²] − (s/(4|c|)) (y₁(γ) − y₁(0))²`. -/
def Psi (θ : ℝ) (y1 y2 : ℝ → ℝ) : ℝ :=
  (3 / 2) * (∫ t in (0 : ℝ)..(π - θ), (y1 t * deriv y2 t - y2 t * deriv y1 t)) -
    (1 / 2) * (∫ t in (0 : ℝ)..(π - θ), ((deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2)) -
    sin θ / (4 * |cos θ|) * (y1 (π - θ) - y1 0) ^ 2

/-- The phase `ν (t − γ/2)` of the stationary curve (Section 17.7). -/
def phase (θ t : ℝ) : ℝ := Teardrop.ν θ * (t - (π - θ) / 2)

/-- The odd mode of the stationary curve, normalized by `P = 1`: the wall components
`f_e = cos νσ + sin νσ / χ` and `g_e = −cos νσ + sin νσ / χ`, `σ = t − γ/2` (Section 17.7). -/
def fe (θ t : ℝ) : ℝ := cos (phase θ t) + sin (phase θ t) / Teardrop.χ θ

def ge (θ t : ℝ) : ℝ := -cos (phase θ t) + sin (phase θ t) / Teardrop.χ θ

/-- The momentum `p = f_e e₁ − g_e e₂` of the stationary curve. -/
def pe1 (θ t : ℝ) : ℝ := fe θ t * sin (θ + t) - ge θ t * sin t

def pe2 (θ t : ℝ) : ℝ := -fe θ t * cos (θ + t) + ge θ t * cos t

/-- The stationary curve `y_e = R⁻¹ (p − p(0)) / 3` from the origin (`p − 3 R y_e` is constant). -/
def Ye1 (θ t : ℝ) : ℝ := (pe2 θ t - pe2 θ 0) / 3

def Ye2 (θ t : ℝ) : ℝ := -(pe1 θ t - pe1 θ 0) / 3

/-- `D = (1 + c) cos X + (1 − c) sin X / χ` (Section 17.7). -/
def Dc (θ : ℝ) : ℝ := (1 + cos θ) * cos (Teardrop.X θ) + (1 - cos θ) * sin (Teardrop.X θ) / Teardrop.χ θ

/-- `N = (1 − 2c) cos X + (1 + 2c) sin X / χ`, so that `(2 + c) N = Ξ` (Section 17.7). -/
def Nc (θ : ℝ) : ℝ :=
  (1 - 2 * cos θ) * cos (Teardrop.X θ) + (1 + 2 * cos θ) * sin (Teardrop.X θ) / Teardrop.χ θ

section Stationary

variable {θ : ℝ} (h : Teardrop.Angle θ)
include h

theorem nu_chi : Teardrop.ν θ * Teardrop.χ θ * sin θ = 2 + cos θ := by
  rw [Teardrop.ν, div_mul_eq_mul_div, div_mul_cancel₀ _ h.sin_ne, Teardrop.sigmaHat_mul_χ]

theorem nu_sin : Teardrop.ν θ * sin θ = Teardrop.χ θ * (2 - cos θ) := by
  rw [Teardrop.ν, div_mul_cancel₀ _ h.sin_ne, Teardrop.χ_mul_two_sub_cos]

omit h in
theorem hasDerivAt_phase (t : ℝ) : HasDerivAt (phase θ) (Teardrop.ν θ) t := by
  unfold phase
  simpa using ((hasDerivAt_id t).sub_const ((π - θ) / 2)).const_mul (Teardrop.ν θ)

theorem hasDerivAt_fe (t : ℝ) :
    HasDerivAt (fe θ) ((-cos θ * fe θ t - 2 * ge θ t) / sin θ) t := by
  have hχ := h.χ_pos.ne'
  have hs := h.sin_ne
  have hd := (hasDerivAt_phase (θ := θ) t)
  have h1 := hd.cos.add (hd.sin.div_const (Teardrop.χ θ))
  refine h1.congr_deriv ?_
  have hA := nu_chi h
  have hB := nu_sin h
  simp only [fe, ge]
  field_simp
  linear_combination (-sin (phase θ t)) * hA + cos (phase θ t) * hB

theorem hasDerivAt_ge (t : ℝ) :
    HasDerivAt (ge θ) ((2 * fe θ t + cos θ * ge θ t) / sin θ) t := by
  have hχ := h.χ_pos.ne'
  have hs := h.sin_ne
  have hd := (hasDerivAt_phase (θ := θ) t)
  have h1 := hd.cos.neg.add (hd.sin.div_const (Teardrop.χ θ))
  refine h1.congr_deriv ?_
  have hA := nu_chi h
  have hB := nu_sin h
  simp only [fe, ge]
  field_simp
  linear_combination sin (phase θ t) * hA + cos (phase θ t) * hB

theorem hasDerivAt_pe2 (t : ℝ) :
    HasDerivAt (pe2 θ) (3 * (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ) t := by
  have hs := h.sin_ne
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := ((hasDerivAt_fe h t).mul hθt.cos).neg.add ((hasDerivAt_ge h t).mul (hasDerivAt_cos t))
  have e : pe2 θ = fun x => -(fe θ x * cos (θ + x)) + ge θ x * cos x := by
    funext x; simp only [pe2]; ring
  rw [e]
  refine h1.congr_deriv ?_
  field_simp
  rw [cos_add, sin_add]
  linear_combination (fe θ t * cos t) * sin_sq_add_cos_sq θ

theorem hasDerivAt_pe1 (t : ℝ) :
    HasDerivAt (pe1 θ) (-(3 * (ge θ t * sin (θ + t) + fe θ t * sin t)) / sin θ) t := by
  have hs := h.sin_ne
  have hθt : HasDerivAt (fun t => θ + t) 1 t := by simpa using (hasDerivAt_id t).const_add θ
  have h1 := ((hasDerivAt_fe h t).mul hθt.sin).sub ((hasDerivAt_ge h t).mul (hasDerivAt_sin t))
  refine h1.congr_deriv ?_
  field_simp
  rw [cos_add, sin_add]
  linear_combination (-(fe θ t * sin t)) * sin_sq_add_cos_sq θ

theorem hasDerivAt_Ye1 (t : ℝ) :
    HasDerivAt (Ye1 θ) ((ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ) t := by
  have := ((hasDerivAt_pe2 h t).sub_const (pe2 θ 0)).div_const 3
  refine this.congr_deriv ?_
  field_simp

theorem hasDerivAt_Ye2 (t : ℝ) :
    HasDerivAt (Ye2 θ) ((ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ) t := by
  have := (((hasDerivAt_pe1 h t).sub_const (pe1 θ 0)).neg).div_const 3
  have e : Ye2 θ = fun x => -(pe1 θ x - pe1 θ 0) / 3 := rfl
  rw [e]
  refine this.congr_deriv ?_
  field_simp

omit h in
theorem Ye1_zero : Ye1 θ 0 = 0 := by simp [Ye1]

omit h in
theorem Ye2_zero : Ye2 θ 0 = 0 := by simp [Ye2]

theorem phase_zero : phase θ 0 = -Teardrop.X θ := by
  rw [phase, ← h.ν_mul_half_gamma]; ring

theorem phase_gamma : phase θ (π - θ) = Teardrop.X θ := by
  rw [phase, ← h.ν_mul_half_gamma]; ring

theorem Ye2_gamma : Ye2 θ (π - θ) = 0 := by
  simp only [Ye2, pe1, fe, ge, phase_zero h, phase_gamma h, cos_neg, sin_neg,
    show θ + (π - θ) = π by ring, sin_pi, sin_pi_sub, add_zero, sin_zero]
  ring

theorem Ye1_gamma : Ye1 θ (π - θ) = 2 * Dc θ / 3 := by
  simp only [Ye1, pe2, fe, ge, phase_zero h, phase_gamma h, cos_neg, sin_neg,
    show θ + (π - θ) = π by ring, cos_pi, cos_pi_sub, add_zero, cos_zero, Dc]
  ring

/-- `e₁ · y_e' = f_e`. -/
theorem e1_Ye (t : ℝ) :
    (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ * sin (θ + t) -
      (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ * cos (θ + t) = fe θ t := by
  have hs := h.sin_ne
  field_simp
  rw [cos_add, sin_add]
  linear_combination (fe θ t * sin θ) * sin_sq_add_cos_sq t

/-- `e₂ · y_e' = −g_e`. -/
theorem e2_Ye (t : ℝ) :
    (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ * sin t -
      (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ * cos t = -ge θ t := by
  have hs := h.sin_ne
  field_simp
  rw [cos_add, sin_add]
  linear_combination (-(ge θ t * sin θ)) * sin_sq_add_cos_sq t

/-- `y_e' · p = f_e² + g_e²`. -/
theorem Ye_p (t : ℝ) :
    (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ * pe1 θ t +
      (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ * pe2 θ t = fe θ t ^ 2 + ge θ t ^ 2 := by
  have hs := h.sin_ne
  simp only [pe1, pe2]
  field_simp
  rw [cos_add, sin_add]
  linear_combination (fe θ t ^ 2 * sin θ + ge θ t ^ 2 * sin θ) * sin_sq_add_cos_sq t

theorem Dc_pos : 0 < Dc θ := by
  have := h.cos_X_nonneg
  have := h.sin_X_pos
  have := h.χ_pos
  have := h.neg_one_lt_cos
  have := h.cos_nonpos
  unfold Dc
  have : 0 < (1 - cos θ) * sin (Teardrop.X θ) / Teardrop.χ θ := by
    apply div_pos (mul_pos (by linarith) (by assumption)) (by assumption)
  nlinarith

/-- `N > 0`: `(2 + c) N = 2 (2 + c) s² Φ₊ ρ_A(0)` and `ρ_A(0) > 0` (Lemma 14.2.3). -/
theorem Nc_pos : 0 < Nc θ := by
  have hχ := h.χ_pos
  have hs := h.sin_pos
  have h2 := Teardrop.two_add_cos_pos θ
  have hΦ := h.Φ_pos
  have hρ := h.ρA_zero_pos
  have hσχ := Teardrop.sigmaHat_mul_χ θ
  have hχσ := Teardrop.χ_mul_two_sub_cos θ
  have hχ2 : Teardrop.χ θ ^ 2 * (2 - cos θ) = 2 + cos θ := by
    rw [← hσχ, ← hχσ]; ring
  have e : (2 + cos θ) * Nc θ = 2 * (2 + cos θ) * sin θ ^ 2 *
      (cos (Teardrop.X θ) + Teardrop.χ θ * sin (Teardrop.X θ)) * Teardrop.ρA θ 0 := by
    have hΦ' : cos (Teardrop.X θ) + sin (Teardrop.X θ) * Teardrop.χ θ ≠ 0 := by
      rw [mul_comm]; exact hΦ.ne'
    rw [h.ρA_zero_eq, Teardrop.m, Nc]
    field_simp
    linear_combination (-2 * Teardrop.χ θ * cos (Teardrop.X θ) -
      2 * Teardrop.χ θ ^ 2 * sin (Teardrop.X θ)) * sin_sq_add_cos_sq θ +
      (-(sin (Teardrop.X θ) * (1 + 2 * cos θ))) * hχ2
  have : 0 < (2 + cos θ) * Nc θ := by rw [e]; positivity
  exact pos_of_mul_pos_right this h2.le

theorem continuous_fe : Continuous (fe θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fe h t).continuousAt

theorem continuous_ge : Continuous (ge θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ge h t).continuousAt

theorem continuous_Ye1 : Continuous (Ye1 θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Ye1 h t).continuousAt

theorem continuous_Ye2 : Continuous (Ye2 θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Ye2 h t).continuousAt

theorem continuous_pe1 : Continuous (pe1 θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_pe1 h t).continuousAt

theorem continuous_pe2 : Continuous (pe2 θ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_pe2 h t).continuousAt

theorem deriv_Ye1 : deriv (Ye1 θ) = fun t => (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ :=
  funext fun t => (hasDerivAt_Ye1 h t).deriv

theorem deriv_Ye2 : deriv (Ye2 θ) = fun t => (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ :=
  funext fun t => (hasDerivAt_Ye2 h t).deriv

/-- **The area of the stationary curve** (proof of Theorem 17.7.3): integrating
`(3/2) y × y' − ½ y' · E y' = −½ (y · p)'` gives `Ψ(y_e) = −s D N / (9 |c|)`. -/
theorem psi_Ye (hθ : π / 2 < θ) : Psi θ (Ye1 θ) (Ye2 θ) = -(sin θ * Dc θ * Nc θ) / (9 * |cos θ|) := by
  have hs := h.sin_ne
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [h.lt, pi_pos])
  have cfe := continuous_fe h
  have cge := continuous_ge h
  have cY1 := continuous_Ye1 h
  have cY2 := continuous_Ye2 h
  set v1 : ℝ → ℝ := fun t => (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ with hv1
  set v2 : ℝ → ℝ := fun t => (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ with hv2
  have cv1 : Continuous v1 := by simp only [hv1]; fun_prop
  have cv2 : Continuous v2 := by simp only [hv2]; fun_prop
  set G : ℝ → ℝ := fun t => -(1 / 2) * (Ye1 θ t * pe1 θ t + Ye2 θ t * pe2 θ t) with hG
  set g : ℝ → ℝ := fun t => (3 / 2) * (Ye1 θ t * v2 t - Ye2 θ t * v1 t) -
    (1 / 2) * ((v1 t * sin (θ + t) - v2 t * cos (θ + t)) ^ 2 + (v1 t * sin t - v2 t * cos t) ^ 2)
    with hg
  have hGd : ∀ t, HasDerivAt G (g t) t := fun t => by
    have h1 := (((hasDerivAt_Ye1 h t).mul (hasDerivAt_pe1 h t)).add
      ((hasDerivAt_Ye2 h t).mul (hasDerivAt_pe2 h t))).const_mul (-(1 / 2))
    refine h1.congr_deriv ?_
    have a1 := e1_Ye h t
    have a2 := e2_Ye h t
    have a3 := Ye_p h t
    simp only [hg] at a1 a2 a3 ⊢
    rw [a1, a2]
    have : (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ * pe1 θ t +
        (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ * pe2 θ t = v1 t * pe1 θ t + v2 t * pe2 θ t :=
      rfl
    rw [this] at a3
    have e3 : -(3 * (ge θ t * sin (θ + t) + fe θ t * sin t)) / sin θ = -3 * v2 t := by
      simp only [hv2]; ring
    have e4 : 3 * (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ = 3 * v1 t := by
      simp only [hv1]; ring
    rw [e3, e4]
    linear_combination (-(1 / 2)) * a3
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hint : ∫ t in (0 : ℝ)..(π - θ), g t = G (π - θ) - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hGd t) (hgc.intervalIntegrable _ _)
  have hsplit : Psi θ (Ye1 θ) (Ye2 θ) = (∫ t in (0 : ℝ)..(π - θ), g t) -
      sin θ / (4 * |cos θ|) * (Ye1 θ (π - θ) - Ye1 θ 0) ^ 2 := by
    rw [Psi, deriv_Ye1 h, deriv_Ye2 h, ← hv1, ← hv2]
    congr 1
    rw [hg, intervalIntegral.integral_sub
      (f := fun t => (3 / 2) * (Ye1 θ t * v2 t - Ye2 θ t * v1 t))
      (g := fun t => (1 / 2) * ((v1 t * sin (θ + t) - v2 t * cos (θ + t)) ^ 2 +
        (v1 t * sin t - v2 t * cos t) ^ 2))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, hint]
  simp only [hG, Ye1_zero, Ye2_zero, Ye1_gamma h, Ye2_gamma h, zero_mul, add_zero, mul_zero,
    sub_zero]
  rw [abs_of_neg hc]
  have hp : pe1 θ (π - θ) = -(sin θ * (-cos (Teardrop.X θ) + sin (Teardrop.X θ) / Teardrop.χ θ)) := by
    simp only [pe1, fe, ge, phase_gamma h, show θ + (π - θ) = π by ring, sin_pi, sin_pi_sub]
    ring
  rw [hp]
  have hχ := h.χ_pos.ne'
  have hc' := hc.ne
  simp only [Dc, Nc]
  field_simp
  ring

end Stationary


/-! ## Theorem 17.7.3 for the full turn -/

/-- The integrand of `Ψ` without the tip term. -/
def Fint (θ : ℝ) (y1 y2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 / 2) * (y1 t * deriv y2 t - y2 t * deriv y1 t) -
    (1 / 2) * ((deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2)

theorem bm_Fint {θ : ℝ} {y1 y2 : ℝ → ℝ} (h1 : LipI (π - θ) y1) (h2 : LipI (π - θ) y2) :
    BM (π - θ) (Fint θ y1 y2) := by
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ) f := fun f hf => BM.of_continuous hf
  exact ((((BM.of_lip h1).mul (BM.deriv h2)).sub ((BM.of_lip h2).mul (BM.deriv h1))).const_mul
    _).sub (((((((BM.deriv h1).mul (bc _ (by fun_prop))).sub ((BM.deriv h2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2))).const_mul _)

theorem psi_eq_integral {θ : ℝ} (hγ : 0 ≤ π - θ) {y1 y2 : ℝ → ℝ} (h1 : LipI (π - θ) y1)
    (h2 : LipI (π - θ) y2) :
    Psi θ y1 y2 = (∫ t in (0 : ℝ)..(π - θ), Fint θ y1 y2 t) -
      sin θ / (4 * |cos θ|) * (y1 (π - θ) - y1 0) ^ 2 := by
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ) f := fun f hf => BM.of_continuous hf
  have bA : BM (π - θ) fun t => y1 t * deriv y2 t - y2 t * deriv y1 t :=
    ((BM.of_lip h1).mul (BM.deriv h2)).sub ((BM.of_lip h2).mul (BM.deriv h1))
  have bK : BM (π - θ) fun t => (deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2 :=
    ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub ((BM.deriv h2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2)
  rw [Psi]
  congr 1
  simp only [Fint]
  rw [intervalIntegral.integral_sub ((bA.ii hγ).const_mul _) ((bK.ii hγ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

section Full

variable {θ : ℝ} (h : Teardrop.Angle θ)
include h

theorem contDiff_Ye1 : ContDiff ℝ 1 (Ye1 θ) := by
  rw [contDiff_one_iff_deriv, deriv_Ye1 h]
  exact ⟨fun t => (hasDerivAt_Ye1 h t).differentiableAt,
    by have := continuous_fe h; have := continuous_ge h; fun_prop⟩

theorem contDiff_Ye2 : ContDiff ℝ 1 (Ye2 θ) := by
  rw [contDiff_one_iff_deriv, deriv_Ye2 h]
  exact ⟨fun t => (hasDerivAt_Ye2 h t).differentiableAt,
    by have := continuous_fe h; have := continuous_ge h; fun_prop⟩

/-- **The splitting** `y = (x₀, 0) + μ y_e + η` (proof of Theorem 17.7.3): with
`μ = 3 (y₁(γ) − y₁(0)) / (2D)`, `η` vanishes at both ends and `Ψ(y) = Ψ(η) + μ² Ψ(y_e)`; the
cross term is the derivative of `(3/2) y_e × η − η · p`, since `p' = 3 R y_e'`. -/
theorem psi_split (hθ : π / 2 < θ) {y1 y2 : ℝ → ℝ} (h1 : LipI (π - θ) y1)
    (h2 : LipI (π - θ) y2) (a2 : y2 0 = 0) (b2 : y2 (π - θ) = 0) :
    Psi θ y1 y2 =
      Psi θ (fun t => y1 t - y1 0 - 3 * (y1 (π - θ) - y1 0) / (2 * Dc θ) * Ye1 θ t)
          (fun t => y2 t - 3 * (y1 (π - θ) - y1 0) / (2 * Dc θ) * Ye2 θ t) +
        (3 * (y1 (π - θ) - y1 0) / (2 * Dc θ)) ^ 2 * Psi θ (Ye1 θ) (Ye2 θ) := by
  have hγ := h.gamma_pos.le
  have hD := (Dc_pos h).ne'
  have hs := h.sin_ne
  set γ := π - θ with hγdef
  have Y1γ : Ye1 θ γ = 2 * Dc θ / 3 := Ye1_gamma h
  have Y2γ : Ye2 θ γ = 0 := Ye2_gamma h
  set μ := 3 * (y1 γ - y1 0) / (2 * Dc θ) with hμ
  set η1 : ℝ → ℝ := fun t => y1 t - y1 0 - μ * Ye1 θ t with hη1
  set η2 : ℝ → ℝ := fun t => y2 t - μ * Ye2 θ t with hη2
  have lY1 : LipI γ (Ye1 θ) := LipI.of_contDiff (contDiff_Ye1 h)
  have lY2 : LipI γ (Ye2 θ) := LipI.of_contDiff (contDiff_Ye2 h)
  have l1 : LipI γ η1 := (h1.sub (LipI.const _ _)).sub (lY1.const_mul μ)
  have l2 : LipI γ η2 := h2.sub (lY2.const_mul μ)
  have e1γ : η1 γ = 0 := by
    simp only [hη1, Y1γ, hμ]; field_simp; ring
  have e10 : η1 0 = 0 := by simp [hη1, Ye1_zero]
  -- the tip terms
  rw [psi_eq_integral hγ h1 h2, psi_eq_integral hγ l1 l2,
    psi_eq_integral hγ lY1 lY2, e1γ, e10, Y1γ, Ye1_zero]
  have htip : sin θ / (4 * |cos θ|) * (y1 γ - y1 0) ^ 2 =
      μ ^ 2 * (sin θ / (4 * |cos θ|) * (2 * Dc θ / 3 - 0) ^ 2) := by
    simp only [hμ]; field_simp; ring
  rw [htip]
  -- the cross term and the constant term
  set v1 : ℝ → ℝ := fun t => (ge θ t * cos (θ + t) + fe θ t * cos t) / sin θ with hv1
  set v2 : ℝ → ℝ := fun t => (ge θ t * sin (θ + t) + fe θ t * sin t) / sin θ with hv2
  set H : ℝ → ℝ := fun t => (3 / 2) * (Ye1 θ t * η2 t - Ye2 θ t * η1 t) -
    (η1 t * pe1 θ t + η2 t * pe2 θ t) with hH
  set Z : ℝ → ℝ := fun t => (3 / 2) * (η1 t * v2 t + Ye1 θ t * deriv η2 t - η2 t * v1 t -
    Ye2 θ t * deriv η1 t) - (fe θ t * (deriv η1 t * sin (θ + t) - deriv η2 t * cos (θ + t)) -
      ge θ t * (deriv η1 t * sin t - deriv η2 t * cos t)) with hZ
  have hd : ∀ᵐ t, t ∈ Ioo 0 γ → DifferentiableAt ℝ y1 t ∧ DifferentiableAt ℝ y2 t := by
    filter_upwards [h1.ae_diff hγ, h2.ae_diff hγ] with t d1 d2 ht using ⟨d1 ht, d2 ht⟩
  have dη1 : ∀ t, DifferentiableAt ℝ y1 t →
      HasDerivAt η1 (deriv y1 t - μ * v1 t) t := fun t d => by
    have := (d.hasDerivAt.sub_const (y1 0)).sub ((hasDerivAt_Ye1 h t).const_mul μ)
    exact this
  have dη2 : ∀ t, DifferentiableAt ℝ y2 t →
      HasDerivAt η2 (deriv y2 t - μ * v2 t) t := fun t d => by
    have := d.hasDerivAt.sub ((hasDerivAt_Ye2 h t).const_mul μ)
    exact this
  have hZ0 : ∫ t in (0 : ℝ)..γ, Z t = 0 := by
    have hHd : ∀ᵐ t, t ∈ Ioo 0 γ → HasDerivAt H (Z t) t := by
      filter_upwards [hd] with t ht ht'
      obtain ⟨d1, d2⟩ := ht ht'
      have k1 := dη1 t d1
      have k2 := dη2 t d2
      have hh := (((hasDerivAt_Ye1 h t).mul k2).sub ((hasDerivAt_Ye2 h t).mul k1)).const_mul
        (3 / 2) |>.sub ((k1.mul (hasDerivAt_pe1 h t)).add (k2.mul (hasDerivAt_pe2 h t)))
      refine hh.congr_deriv ?_
      have a3 := Ye_p h t
      simp only [hZ, k1.deriv, k2.deriv]
      simp only [hZ, hv1, hv2, pe1, pe2] at a3 ⊢
      field_simp
      ring
    have lH : LipI γ H :=
      (((lY1.mul l2).sub (lY2.mul l1)).const_mul _).sub
        ((l1.mul (LipI.of_contDiff (contDiff_one_iff_deriv.2
          ⟨fun t => (hasDerivAt_pe1 h t).differentiableAt, by
            rw [show deriv (pe1 θ) = _ from funext fun t => (hasDerivAt_pe1 h t).deriv]
            have := continuous_fe h; have := continuous_ge h; fun_prop⟩))).add
        (l2.mul (LipI.of_contDiff (contDiff_one_iff_deriv.2
          ⟨fun t => (hasDerivAt_pe2 h t).differentiableAt, by
            rw [show deriv (pe2 θ) = _ from funext fun t => (hasDerivAt_pe2 h t).deriv]
            have := continuous_fe h; have := continuous_ge h; fun_prop⟩))))
    rw [ftc hγ lH hHd]
    have e20 : η2 0 = 0 := by simp [hη2, a2, Ye2_zero]
    have e2γ : η2 γ = 0 := by simp [hη2, b2, Y2γ]
    simp only [hH, e10, e20, e1γ, e2γ]
    ring
  have hy2 : ∫ t in (0 : ℝ)..γ, deriv y2 t = 0 := by
    rw [(h2.ac hγ).integral_deriv_eq_sub, a2, b2, sub_zero]
  -- the pointwise identity
  have hpt : ∀ᵐ t, t ∈ Ioo 0 γ → Fint θ y1 y2 t =
      Fint θ η1 η2 t + μ ^ 2 * Fint θ (Ye1 θ) (Ye2 θ) t + μ * Z t +
        (3 / 2) * y1 0 * deriv y2 t := by
    filter_upwards [hd] with t ht ht'
    obtain ⟨d1, d2⟩ := ht ht'
    have k1 := (dη1 t d1).deriv
    have k2 := (dη2 t d2).deriv
    have a1 := e1_Ye h t
    have a2' := e2_Ye h t
    simp only [Fint, hZ, k1, k2, deriv_Ye1 h, deriv_Ye2 h, ← hv1, ← hv2] at a1 a2' ⊢
    simp only [hη1, hη2]
    linear_combination (-(μ * ((deriv y1 t - μ * v1 t) * sin (θ + t) -
      (deriv y2 t - μ * v2 t) * cos (θ + t)))) * a1 +
      (-(μ * ((deriv y1 t - μ * v1 t) * sin t - (deriv y2 t - μ * v2 t) * cos t))) * a2'
  have cfe := continuous_fe h
  have cge := continuous_ge h
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM γ f := fun f hf => BM.of_continuous hf
  have bv1 : BM γ v1 := bc _ (by simp only [hv1]; fun_prop)
  have bv2 : BM γ v2 := bc _ (by simp only [hv2]; fun_prop)
  have bZ : BM γ Z :=
    (((((BM.of_lip l1).mul bv2).add ((BM.of_lip lY1).mul (BM.deriv l2))).sub
      ((BM.of_lip l2).mul bv1)).sub ((BM.of_lip lY2).mul (BM.deriv l1))).const_mul _ |>.sub
      (((bc _ cfe).mul (((BM.deriv l1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv l2).mul (bc _ (by fun_prop))))).sub
        ((bc _ cge).mul (((BM.deriv l1).mul (bc _ (by fun_prop))).sub
          ((BM.deriv l2).mul (bc _ (by fun_prop))))))
  have iη := (bm_Fint (θ := θ) l1 l2).ii hγ
  have iY := (bm_Fint (θ := θ) lY1 lY2).ii hγ
  have iZ := bZ.ii hγ
  have iy2 := (BM.deriv h2).ii hγ
  rw [integral_congr_ioo hγ hpt, intervalIntegral.integral_add ((iη.add (iY.const_mul _)).add
    (iZ.const_mul _)) (iy2.const_mul _), intervalIntegral.integral_add (iη.add (iY.const_mul _))
    (iZ.const_mul _), intervalIntegral.integral_add iη (iY.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hZ0, hy2]
  ring

/-- **Theorem 17.7.3** for the full turn (`ε = 0`), for Lipschitz curves: `Ψ(y) ≤ 0` for every
`y` with `y₂(0) = y₂(γ) = 0`, and `Ψ(y) = 0` only for the constant curves `y ≡ (x₀, 0)` (the
horizontal translations). -/
theorem psi_nonpos (hθ : π / 2 < θ) {y1 y2 : ℝ → ℝ} (h1 : LipI (π - θ) y1)
    (h2 : LipI (π - θ) y2) (a2 : y2 0 = 0) (b2 : y2 (π - θ) = 0) :
    Psi θ y1 y2 ≤ 0 ∧ (Psi θ y1 y2 = 0 → ∀ t ∈ Icc 0 (π - θ), y1 t = y1 0 ∧ y2 t = 0) := by
  have hγ0 := h.gamma_pos
  have hγ1 : π - θ < π / 2 := by linarith
  have hD := (Dc_pos h).ne'
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [h.lt, pi_pos])
  rw [psi_split h hθ h1 h2 a2 b2]
  set μ := 3 * (y1 (π - θ) - y1 0) / (2 * Dc θ) with hμ
  set η1 : ℝ → ℝ := fun t => y1 t - y1 0 - μ * Ye1 θ t with hη1
  set η2 : ℝ → ℝ := fun t => y2 t - μ * Ye2 θ t with hη2
  have lY1 : LipI (π - θ) (Ye1 θ) := LipI.of_contDiff (contDiff_Ye1 h)
  have lY2 : LipI (π - θ) (Ye2 θ) := LipI.of_contDiff (contDiff_Ye2 h)
  have l1 : LipI (π - θ) η1 := (h1.sub (LipI.const _ _)).sub (lY1.const_mul μ)
  have l2 : LipI (π - θ) η2 := h2.sub (lY2.const_mul μ)
  have e1γ : η1 (π - θ) = 0 := by
    simp only [hη1, Ye1_gamma h, hμ]; field_simp; ring
  have e10 : η1 0 = 0 := by simp [hη1, Ye1_zero]
  have e20 : η2 0 = 0 := by simp [hη2, a2, Ye2_zero]
  have e2γ : η2 (π - θ) = 0 := by simp [hη2, b2, Ye2_gamma h]
  -- `Ψ(η)` is the closed-curve expression of Lemma 17.7.1
  have hcc := closed_curves hγ0 hγ1 l1 l2 e10 e20 e1γ e2γ
  have hPη : Psi θ η1 η2 = (3 / 2) * (∫ t in (0 : ℝ)..(π - θ),
      (η1 t * deriv η2 t - η2 t * deriv η1 t)) - (1 / 2) * (∫ t in (0 : ℝ)..(π - θ),
        ((deriv η1 t * sin (π - θ - t) + deriv η2 t * cos (π - θ - t)) ^ 2 +
          (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) := by
    rw [Psi, e1γ, e10]
    have : ∀ t, (deriv η1 t * sin (θ + t) - deriv η2 t * cos (θ + t)) ^ 2 =
        (deriv η1 t * sin (π - θ - t) + deriv η2 t * cos (π - θ - t)) ^ 2 := fun t => by
      rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub, cos_pi_sub]; ring
    simp only [this]
    ring
  rw [← hPη] at hcc
  have hY := psi_Ye h hθ
  have hYneg : Psi θ (Ye1 θ) (Ye2 θ) < 0 := by
    rw [hY, abs_of_neg hc]
    have := mul_pos (mul_pos h.sin_pos (Dc_pos h)) (Nc_pos h)
    apply div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hμ2 := sq_nonneg μ
  have hprod : μ ^ 2 * Psi θ (Ye1 θ) (Ye2 θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ2 hYneg.le
  refine ⟨by linarith [hcc.1], fun h0 t ht => ?_⟩
  have hη0 : Psi θ η1 η2 = 0 := by linarith [hcc.1]
  have hμ0 : μ = 0 := by
    have : μ ^ 2 * Psi θ (Ye1 θ) (Ye2 θ) = 0 := by linarith [hcc.1]
    rcases mul_eq_zero.1 this with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    · exact absurd h hYneg.ne
  obtain ⟨z1, z2⟩ := hcc.2 hη0 t ht
  simp only [hη1, hη2, hμ0, zero_mul, sub_zero] at z1 z2
  exact ⟨by linarith, z2⟩

end Full

end AngledSofa.Obtuse.Concavity
