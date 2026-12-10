import SofaProof.Obtuse.Indicatrix

/-!
# The one-dimensional area formula with multiplicity (proof of `BanachIndicatrix`)

This file proves `BanachIndicatrix` (`banachIndicatrix`), the one-dimensional area formula
with multiplicity used in the proof of Lemma 17.4.1 ([EG15, Section 3.3]), together with the
strengthening `indicatrix` used for Theorem 17.4.2: almost every height avoids the image of any
given null set of times, and the crossing sum is integrable.

## Proof

Let `p` be Lipschitz on `I = [a, b]` and `G ⊆ (a, b)` the set of times where `p` is
differentiable with `p′ ≠ 0`.

* The image `p(I ∖ G)` is null: `I ∖ G` consists of the two endpoints, a null set of times of
  non-differentiability (Rademacher), whose image is null since `p` is Lipschitz, and the
  critical times, whose image is null by Sard's lemma
  (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).
* `G` is partitioned into countably many measurable pieces on which `p` is injective
  (`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`).
* On each piece the injective change of variables (`lintegral_image_eq_lintegral_abs_deriv_mul`)
  applies; summing over the pieces gives `∫⁻ ∑_{p t = h} φ t dh = ∫⁻_G |p′| φ` for measurable
  `φ ≥ 0`. With `φ = 1` this shows that almost every height has finitely many crossings.
* The signed formula follows by splitting `g · sgn p′` into positive and negative parts.
-/

noncomputable section

namespace AngledSofa.Obtuse

open MeasureTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace Banach

variable {p : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0}

/-- A map that is Lipschitz on `s` sends null subsets of `s` to null sets. -/
theorem image_null {s t : Set ℝ} (hp : LipschitzOnWith C p s) (hts : t ⊆ s)
    (ht : volume t = 0) : volume (p '' t) = 0 := by
  have := (hp.mono hts).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, ht, mul_zero] at this
  exact nonpos_iff_eq_zero.1 this

/-- Sard's lemma in dimension one: the critical values form a null set. -/
theorem image_critical_null (p : ℝ → ℝ) (s : Set ℝ)
    (hs : ∀ t ∈ s, DifferentiableAt ℝ p t ∧ deriv p t = 0) : volume (p '' s) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun t => fderiv ℝ p t)
    (fun t ht => (hs t ht).1.hasFDerivAt.hasFDerivWithinAt) (fun t ht => ?_)
  have h0 : fderiv ℝ p t = 0 := by
    ext
    simp [(hs t ht).2]
  simp [h0]

/-- The regular times: interior times of differentiability with nonzero derivative. -/
def goodSet (p : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {t | t ∈ Ioo a b ∧ DifferentiableAt ℝ p t ∧ deriv p t ≠ 0}

theorem measurableSet_goodSet (p : ℝ → ℝ) (a b : ℝ) : MeasurableSet (goodSet p a b) :=
  measurableSet_Ioo.inter ((measurableSet_of_differentiableAt ℝ p).inter
    (measurable_deriv p (measurableSet_singleton 0).compl))

theorem goodSet_subset : goodSet p a b ⊆ Icc a b := fun _ ht => Ioo_subset_Icc_self ht.1

/-- The image of the irregular times is null. -/
theorem image_bad_null (hp : LipschitzOnWith C p (Icc a b)) :
    volume (p '' (Icc a b \ goodSet p a b)) = 0 := by
  have hsub : Icc a b \ goodSet p a b ⊆ ({a, b} : Set ℝ) ∪
      ({t | t ∈ Ioo a b ∧ ¬DifferentiableAt ℝ p t} ∪
        {t | t ∈ Ioo a b ∧ DifferentiableAt ℝ p t ∧ deriv p t = 0}) := by
    rintro t ⟨ht, hg⟩
    by_cases hIoo : t ∈ Ioo a b
    · right
      by_cases hd : DifferentiableAt ℝ p t
      · right; refine ⟨hIoo, hd, ?_⟩
        by_contra h0; exact hg ⟨hIoo, hd, h0⟩
      · left; exact ⟨hIoo, hd⟩
    · left
      rcases eq_or_lt_of_le ht.1 with h | h
      · simp [h]
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · simp [h']
      exact absurd ⟨h, h'⟩ hIoo
  have hnd : volume {t | t ∈ Ioo a b ∧ ¬DifferentiableAt ℝ p t} = 0 := by
    have := hp.ae_differentiableWithinAt_of_mem_real
    rw [ae_iff] at this
    refine measure_mono_null (fun t ht => ?_) this
    intro hw
    exact ht.2 ((hw (Ioo_subset_Icc_self ht.1)).differentiableAt (Icc_mem_nhds ht.1.1 ht.1.2))
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_union, image_union]
  refine measure_union_null ((Set.toFinite _).image p |>.measure_zero _)
    (measure_union_null (image_null hp (fun t ht => Ioo_subset_Icc_self ht.1) hnd)
      (image_critical_null p _ fun t ht => ht.2))

/-! ## Injective pieces -/

/-- The radius function for the partition: half the slope, or `1` for the zero map. -/
def radius (A : ℝ →L[ℝ] ℝ) : ℝ≥0 := if A 1 = 0 then 1 else ‖A 1‖₊ / 2

theorem radius_ne_zero (A : ℝ →L[ℝ] ℝ) : radius A ≠ 0 := by
  unfold radius
  split_ifs with h
  · exact one_ne_zero
  · exact div_ne_zero (nnnorm_ne_zero_iff.2 h) two_ne_zero

/-- `G` is the disjoint union of countably many measurable pieces on which `p` is injective. -/
theorem exists_pieces (p : ℝ → ℝ) (a b : ℝ) :
    ∃ E : ℕ → Set ℝ, Pairwise (Disjoint on E) ∧ (∀ n, MeasurableSet (E n)) ∧
      (⋃ n, E n) = goodSet p a b ∧ ∀ n, InjOn p (E n) := by
  set G := goodSet p a b
  obtain ⟨t, A, hdisj, hmeas, hcov, happrox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt p G (fun t => fderiv ℝ p t)
      (fun t ht => ht.2.1.hasFDerivAt.hasFDerivWithinAt) radius radius_ne_zero
  refine ⟨fun n => G ∩ t n, fun m n hmn => (hdisj hmn).mono inter_subset_right inter_subset_right,
    fun n => (measurableSet_goodSet p a b).inter (hmeas n), ?_, fun n x hx x' hx' hxx' => ?_⟩
  · rw [← inter_iUnion]; exact inter_eq_left.2 hcov
  · obtain ⟨y, hy, hAy⟩ := hA ⟨x, hx.1⟩ n
    have hd : A n 1 = deriv p y := by rw [hAy, fderiv_apply_one_eq_deriv]
    have hne : A n 1 ≠ 0 := hd ▸ hy.2.2
    have key := happrox n x hx x' hx'
    have hlin : A n (x - x') = (x - x') * A n 1 := by
      rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hxx', sub_self, zero_sub, norm_neg, hlin, radius, if_neg hne, norm_mul] at key
    simp only [NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, Real.norm_eq_abs] at key
    have hpos : 0 < |A n 1| := abs_pos.2 hne
    have : |x - x'| = 0 := by nlinarith [abs_nonneg (x - x')]
    exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-! ## The crossing sum over one piece -/

/-- The contribution of one injective piece `E` with weight `φ`: `φ` at the unique time of `E`
at height `h`, or `0`. -/
def piece (p : ℝ → ℝ) (E : Set ℝ) (φ : ℝ → ℝ≥0∞) (h : ℝ) : ℝ≥0∞ :=
  (p '' E).indicator (fun h => φ (invFunOn p E h)) h

theorem piece_apply {E : Set ℝ} (hE : InjOn p E) (φ : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ E) :
    piece p E φ (p t) = φ t := by
  have : Nonempty ℝ := ⟨0⟩
  rw [piece, indicator_of_mem (mem_image_of_mem p ht), hE.leftInvOn_invFunOn ht]

theorem piece_of_notMem {E : Set ℝ} (φ : ℝ → ℝ≥0∞) {h : ℝ} (hh : h ∉ p '' E) :
    piece p E φ h = 0 :=
  indicator_of_notMem hh _

theorem measurable_piece {E : Set ℝ} (hEm : MeasurableSet E) (hc : ContinuousOn p E)
    (hE : InjOn p E) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (piece p E φ) := by
  refine measurable_of_Ioi fun c => ?_
  have : piece p E φ ⁻¹' Ioi c = p '' (E ∩ φ ⁻¹' Ioi c) := by
    ext h
    simp only [mem_preimage, mem_Ioi, mem_image, mem_inter_iff]
    constructor
    · intro hc'
      by_cases hh : h ∈ p '' E
      · obtain ⟨t, ht, rfl⟩ := hh
        rw [piece_apply hE φ ht] at hc'
        exact ⟨t, ⟨ht, hc'⟩, rfl⟩
      · rw [piece_of_notMem φ hh] at hc'
        exact absurd hc' ENNReal.not_lt_zero
    · rintro ⟨t, ⟨ht, hc'⟩, rfl⟩
      rwa [piece_apply hE φ ht]
  rw [this]
  exact (hEm.inter (hφ measurableSet_Ioi)).image_of_continuousOn_injOn
    (hc.mono inter_subset_left) (hE.mono inter_subset_left)

/-- The injective change of variables on one piece. -/
theorem lintegral_piece {E : Set ℝ} (hEm : MeasurableSet E)
    (hd : ∀ t ∈ E, HasDerivAt p (deriv p t) t) (hc : ContinuousOn p E) (hE : InjOn p E)
    (φ : ℝ → ℝ≥0∞) :
    ∫⁻ h, piece p E φ h = ∫⁻ t in E, ENNReal.ofReal |deriv p t| * φ t := by
  have : Nonempty ℝ := ⟨0⟩
  unfold piece
  rw [lintegral_indicator (hEm.image_of_continuousOn_injOn hc hE),
    lintegral_image_eq_lintegral_abs_deriv_mul hEm (fun t ht => (hd t ht).hasDerivWithinAt) hE]
  refine setLIntegral_congr_fun hEm (fun t ht => ?_)
  simp only [hE.leftInvOn_invFunOn ht]

theorem piece_eq_sum {E : Set ℝ} (hE : InjOn p E) (hEI : E ⊆ Icc a b) (φ : ℝ → ℝ≥0∞) {h : ℝ}
    (F : Finset ℝ) (hF : ∀ t, t ∈ F ↔ t ∈ crossings p a b h) :
    piece p E φ h = ∑ t ∈ F, E.indicator φ t := by
  by_cases hh : h ∈ p '' E
  · obtain ⟨t₀, ht₀, rfl⟩ := hh
    rw [piece_apply hE φ ht₀, Finset.sum_eq_single t₀]
    · rw [indicator_of_mem ht₀]
    · intro t ht hne
      refine indicator_of_notMem (fun htE => hne (hE htE ht₀ ((hF t).1 ht).2)) _
    · intro h0; exact absurd ((hF t₀).2 ⟨hEI ht₀, rfl⟩) h0
  · rw [piece_of_notMem φ hh]
    exact (Finset.sum_eq_zero fun t ht =>
      indicator_of_notMem (fun htE => hh ⟨t, htE, ((hF t).1 ht).2⟩) _).symm

/-- At a height with finitely many crossings, all in the union of the pieces, the sum of the
pieces is the crossing sum. -/
theorem tsum_piece_eq {E : ℕ → Set ℝ} (hdisj : Pairwise (Disjoint on E))
    (hinj : ∀ n, InjOn p (E n)) (hEI : ∀ n, E n ⊆ Icc a b) (φ : ℝ → ℝ≥0∞) {h : ℝ}
    (hfin : (crossings p a b h).Finite) (hsub : crossings p a b h ⊆ ⋃ n, E n) :
    ∑' n, piece p (E n) φ h = ∑ᶠ t ∈ crossings p a b h, φ t := by
  have hF : ∀ t, t ∈ hfin.toFinset ↔ t ∈ crossings p a b h := fun t => hfin.mem_toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp_rw [piece_eq_sum (hinj _) (hEI _) φ _ hF]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hsub ((hF t).1 ht))
  rw [tsum_eq_single n]
  · rw [indicator_of_mem hn]
  · intro m hm
    exact indicator_of_notMem (fun hm' => Set.disjoint_left.1 (hdisj hm) hm' hn) _

/-! ## Summing over the pieces -/

section Main

variable (hp : LipschitzOnWith C p (Icc a b))
include hp

/-- The multiplicity area formula for a measurable weight `φ ≥ 0`. -/
theorem lintegral_tsum_piece {E : ℕ → Set ℝ} (hdisj : Pairwise (Disjoint on E))
    (hmeas : ∀ n, MeasurableSet (E n)) (hU : (⋃ n, E n) = goodSet p a b)
    (hinj : ∀ n, InjOn p (E n)) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ h, ∑' n, piece p (E n) φ h =
      ∫⁻ t in goodSet p a b, ENNReal.ofReal |deriv p t| * φ t := by
  have hEG : ∀ n, E n ⊆ goodSet p a b := fun n => hU ▸ subset_iUnion E n
  have hc : ∀ n, ContinuousOn p (E n) := fun n =>
    hp.continuousOn.mono ((hEG n).trans goodSet_subset)
  have hd : ∀ n, ∀ t ∈ E n, HasDerivAt p (deriv p t) t := fun n t ht =>
    (hEG n ht).2.1.hasDerivAt
  rw [lintegral_tsum (fun n => (measurable_piece (hmeas n) (hc n) (hinj n) hφ).aemeasurable)]
  have : ∀ n, ∫⁻ h, piece p (E n) φ h = ∫⁻ t in E n, ENNReal.ofReal |deriv p t| * φ t :=
    fun n => lintegral_piece (hmeas n) (hd n) (hc n) (hinj n) φ
  simp_rw [this]
  rw [← hU, lintegral_iUnion hmeas hdisj]

theorem lintegral_good_le (φ : ℝ → ℝ≥0∞) :
    ∫⁻ t in goodSet p a b, ENNReal.ofReal |deriv p t| * φ t ≤ C * ∫⁻ t in Icc a b, φ t := by
  calc _ ≤ ∫⁻ t in goodSet p a b, (C : ℝ≥0∞) * φ t := by
        refine setLIntegral_mono' (measurableSet_goodSet p a b) fun t ht => ?_
        gcongr
        have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1.1 ht.1.2) hp
        rw [Real.norm_eq_abs] at this
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal this
    _ ≤ ∫⁻ t in Icc a b, (C : ℝ≥0∞) * φ t := lintegral_mono_set goodSet_subset
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- Almost every height has finitely many crossings, all regular, and none in a given null
set `Z`. -/
theorem ae_regular {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ h, (crossings p a b h).Finite ∧ crossings p a b h ⊆ goodSet p a b ∧
      ∀ t ∈ crossings p a b h, t ∉ Z := by
  obtain ⟨E, hdisj, hmeas, hU, hinj⟩ := exists_pieces p a b
  have hEG : ∀ n, E n ⊆ goodSet p a b := fun n => hU ▸ subset_iUnion E n
  have hc : ∀ n, ContinuousOn p (E n) := fun n =>
    hp.continuousOn.mono ((hEG n).trans goodSet_subset)
  have hnull : volume (p '' (Icc a b \ goodSet p a b) ∪ p '' (Icc a b ∩ Z)) = 0 :=
    measure_union_null (image_bad_null hp)
      (image_null hp inter_subset_left (measure_mono_null inter_subset_right hZ))
  have h1 := measure_eq_zero_iff_ae_notMem.1 hnull
  have hfinint : ∫⁻ h, ∑' n, piece p (E n) 1 h ≠ ∞ := by
    rw [lintegral_tsum_piece hp hdisj hmeas hU hinj measurable_one]
    refine ne_top_of_le_ne_top ?_ (lintegral_good_le hp _)
    simp [Real.volume_Icc, ENNReal.mul_eq_top]
  have h2 := ae_lt_top (Measurable.tsum fun n =>
    measurable_piece (hmeas n) (hc n) (hinj n) measurable_one) hfinint
  filter_upwards [h1, h2] with h hh1 hh2
  have hsubG : crossings p a b h ⊆ goodSet p a b := by
    intro t ht
    by_contra hg
    exact hh1 (Or.inl ⟨t, ⟨ht.1, hg⟩, ht.2⟩)
  refine ⟨?_, hsubG, fun t ht hZt => hh1 (Or.inr ⟨t, ⟨ht.1, hZt⟩, ht.2⟩)⟩
  set S := {n | h ∈ p '' E n}
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hh2.ne
    obtain ⟨F, hFS, hFk⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have hone : ∀ n ∈ F, piece p (E n) 1 h = 1 := fun n hn => by
      rw [piece, indicator_of_mem (show h ∈ p '' E n from hFS hn)]; rfl
    have : (k : ℝ≥0∞) ≤ ∑' n, piece p (E n) 1 h := by
      calc (k : ℝ≥0∞) = ∑ n ∈ F, piece p (E n) 1 h := by
            rw [Finset.sum_congr rfl hone]; simp [hFk]
          _ ≤ _ := ENNReal.sum_le_tsum F
    exact absurd hk (not_lt.2 this)
  refine (hS.biUnion (t := fun n => E n ∩ {t | p t = h}) fun n _ => ?_).subset (fun t ht => ?_)
  · exact Set.Subsingleton.finite
      (fun x hx y hy => hinj n hx.1 hy.1 (hx.2.trans hy.2.symm))
  · have : t ∈ ⋃ n, E n := hU.symm ▸ hsubG ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    exact mem_iUnion₂.2 ⟨n, ⟨t, hn, ht.2⟩, hn, ht.2⟩

end Main

/-! ## The signed formula -/

theorem measurable_sign : Measurable fun x : ℝ => (SignType.sign x : ℝ) := by
  have : (fun x : ℝ => (SignType.sign x : ℝ)) =
      fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
    funext x
    rcases lt_trichotomy x 0 with h | h | h
    · simp [h, not_lt.2 h.le]
    · simp [h]
    · simp [h]
  rw [this]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem abs_sign_le_one (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h <;> simp [h]

section Main

variable (hp : LipschitzOnWith C p (Icc a b))
include hp

/-- The signed formula for a measurable weight. -/
theorem integral_eq_of_measurable (hab : a ≤ b) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : IntegrableOn g (Icc a b)) :
    Integrable (fun h => ∑ᶠ t ∈ crossings p a b h, g t * (SignType.sign (deriv p t) : ℝ)) ∧
      ∫ t in a..b, g t * deriv p t =
        ∫ h, ∑ᶠ t ∈ crossings p a b h, g t * (SignType.sign (deriv p t) : ℝ) := by
  obtain ⟨E, hdisj, hmeas, hU, hinj⟩ := exists_pieces p a b
  have hEG : ∀ n, E n ⊆ goodSet p a b := fun n => hU ▸ subset_iUnion E n
  have hEI : ∀ n, E n ⊆ Icc a b := fun n => (hEG n).trans goodSet_subset
  have hc : ∀ n, ContinuousOn p (E n) := fun n => hp.continuousOn.mono (hEI n)
  set φ : ℝ → ℝ := fun t => g t * (SignType.sign (deriv p t) : ℝ) with hφ
  have hφm : Measurable φ := hgm.mul (measurable_sign.comp (measurable_deriv p))
  set P : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t) with hP
  set N : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (-φ t) with hN
  have hPm : Measurable P := ENNReal.measurable_ofReal.comp hφm
  have hNm : Measurable N := ENNReal.measurable_ofReal.comp hφm.neg
  set AP : ℝ → ℝ≥0∞ := fun h => ∑' n, piece p (E n) P h with hAP
  set AN : ℝ → ℝ≥0∞ := fun h => ∑' n, piece p (E n) N h with hAN
  have hAPm : Measurable AP := Measurable.tsum fun n => measurable_piece (hmeas n) (hc n) (hinj n) hPm
  have hANm : Measurable AN := Measurable.tsum fun n => measurable_piece (hmeas n) (hc n) (hinj n) hNm
  have hgfin : ∫⁻ t in Icc a b, ‖g t‖ₑ ≠ ∞ := hg.2.ne
  have habs : ∀ t, |φ t| ≤ |g t| := fun t => by
    rw [hφ, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le_one _)
  have hPle : ∀ t, P t ≤ ‖g t‖ₑ := fun t => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (habs t))
  have hNle : ∀ t, N t ≤ ‖g t‖ₑ := fun t => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (habs t))
  have hAPfin : ∫⁻ h, AP h ≠ ∞ := by
    rw [hAP, lintegral_tsum_piece hp hdisj hmeas hU hinj hPm]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top hgfin (lintegral_mono hPle))) (lintegral_good_le hp P)
  have hANfin : ∫⁻ h, AN h ≠ ∞ := by
    rw [hAN, lintegral_tsum_piece hp hdisj hmeas hU hinj hNm]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top hgfin (lintegral_mono hNle))) (lintegral_good_le hp N)
  have hae : ∀ᵐ h, ∑ᶠ t ∈ crossings p a b h, φ t = (AP h).toReal - (AN h).toReal := by
    filter_upwards [ae_regular hp (Z := ∅) measure_empty] with h hh
    obtain ⟨hfin, hsub, -⟩ := hh
    have hsub' : crossings p a b h ⊆ ⋃ n, E n := hU.symm ▸ hsub
    rw [hAP, hAN]
    simp only
    rw [tsum_piece_eq hdisj hinj hEI P hfin hsub', tsum_piece_eq hdisj hinj hEI N hfin hsub',
      finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ENNReal.toReal_ofReal']
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hiP := integrable_toReal_of_lintegral_ne_top hAPm.aemeasurable hAPfin
  have hiN := integrable_toReal_of_lintegral_ne_top hANm.aemeasurable hANfin
  refine ⟨(hiP.sub hiN).congr (hae.mono fun h hh => hh.symm), ?_⟩
  rw [integral_congr_ae hae, integral_sub hiP hiN,
    integral_toReal hAPm.aemeasurable (ae_lt_top hAPm hAPfin),
    integral_toReal hANm.aemeasurable (ae_lt_top hANm hANfin), hAP, hAN,
    lintegral_tsum_piece hp hdisj hmeas hU hinj hPm,
    lintegral_tsum_piece hp hdisj hmeas hU hinj hNm]
  have hP' : ∀ t, ENNReal.ofReal |deriv p t| * P t = ENNReal.ofReal (g t * deriv p t) := by
    intro t
    rw [hP, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    calc |deriv p t| * (g t * (SignType.sign (deriv p t) : ℝ))
        = g t * ((SignType.sign (deriv p t) : ℝ) * |deriv p t|) := by ring
      _ = g t * deriv p t := by rw [sign_mul_abs]
  have hN' : ∀ t, ENNReal.ofReal |deriv p t| * N t = ENNReal.ofReal (-(g t * deriv p t)) := by
    intro t
    rw [hN, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    calc |deriv p t| * -(g t * (SignType.sign (deriv p t) : ℝ))
        = -(g t * ((SignType.sign (deriv p t) : ℝ) * |deriv p t|)) := by ring
      _ = -(g t * deriv p t) := by rw [sign_mul_abs]
  simp_rw [hP', hN']
  have hint : Integrable (fun t => g t * deriv p t) (volume.restrict (goodSet p a b)) :=
    (hg.mono_set goodSet_subset).mul_bdd (measurable_deriv p).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_goodSet p a b) fun t (ht : t ∈ goodSet p a b) =>
        norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1.1 ht.1.2) hp)
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (fun t (ht : t ∈ goodSet p a b) => ht.1)]
  rintro t ⟨ht, hG⟩
  by_cases hd : DifferentiableAt ℝ p t
  · have : deriv p t = 0 := by
      by_contra h0
      exact hG ⟨ht, hd, h0⟩
    simp [this]
  · simp [deriv_zero_of_not_differentiableAt hd]

/-- **The one-dimensional area formula with multiplicity**, strengthened: for `p` Lipschitz on
`[a, b]`, `g` integrable there and a null set `Z`, almost every height is regular and has no
crossing in `Z`, the crossing sum `h ↦ ∑_{p t = h} g t sgn p′ t` is integrable, and its
integral is `∫ₐᵇ g p′`. -/
theorem indicatrix (hab : a ≤ b) {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b)) {Z : Set ℝ}
    (hZ : volume Z = 0) :
    (∀ᵐ h, IsRegularHeight p a b h ∧ ∀ t ∈ crossings p a b h, t ∉ Z) ∧
      Integrable (fun h => ∑ᶠ t ∈ crossings p a b h, g t * (SignType.sign (deriv p t) : ℝ)) ∧
      ∫ t in a..b, g t * deriv p t =
        ∫ h, ∑ᶠ t ∈ crossings p a b h, g t * (SignType.sign (deriv p t) : ℝ) := by
  set g' := hg.aestronglyMeasurable.mk g
  have hgm : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg' : IntegrableOn g' (Icc a b) := hg.congr hg.aestronglyMeasurable.ae_eq_mk
  have hae := (ae_restrict_iff' measurableSet_Icc).1 hg.aestronglyMeasurable.ae_eq_mk
  set Z₁ := {t | ¬(t ∈ Icc a b → g t = g' t)}
  have hZ₁ : volume Z₁ = 0 := ae_iff.1 hae
  have hreg := ae_regular hp (Z := Z ∪ Z₁) (measure_union_null hZ hZ₁)
  obtain ⟨hint, heq⟩ := integral_eq_of_measurable hp hab hgm hg'
  have hcongr : (fun h => ∑ᶠ t ∈ crossings p a b h, g' t * (SignType.sign (deriv p t) : ℝ)) =ᵐ[volume]
      fun h => ∑ᶠ t ∈ crossings p a b h, g t * (SignType.sign (deriv p t) : ℝ) := by
    filter_upwards [hreg] with h hh
    obtain ⟨-, -, hZ'⟩ := hh
    refine finsum_mem_congr rfl fun t ht => ?_
    have : t ∉ Z₁ := fun h' => hZ' t ht (Or.inr h')
    simp only [Z₁, mem_ofPred_eq, not_not] at this
    rw [this ht.1]
  refine ⟨?_, hint.congr hcongr, ?_⟩
  · filter_upwards [hreg] with h hh
    obtain ⟨hfin, hsub, hZ'⟩ := hh
    refine ⟨⟨hfin, fun t ht => ?_⟩, fun t ht h' => hZ' t ht (Or.inl h')⟩
    obtain ⟨h1, h2, h3⟩ := hsub ht
    exact ⟨h1, h2.hasDerivAt, h3⟩
  · rw [← integral_congr_ae hcongr, ← heq]
    refine intervalIntegral.integral_congr_ae (hae.mono fun t ht ht' => ?_)
    rw [uIoc_of_le hab] at ht'
    rw [ht (Ioc_subset_Icc_self ht')]

end Main

end Banach

open Banach in
/-- **`BanachIndicatrix`**: the one-dimensional area formula with multiplicity
([EG15, Section 3.3], used in the proof of Lemma 17.4.1). -/
theorem banachIndicatrix : BanachIndicatrix := by
  intro p g a b C hab hp hg
  obtain ⟨h1, -, h3⟩ := indicatrix hp hab hg (Z := ∅) measure_empty
  exact ⟨h1.mono fun h hh => hh.1, h3⟩

end AngledSofa.Obtuse
