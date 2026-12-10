import SofaProof.Paper.Ch17_L1741

/-!
# Lemma 17.4.1 (Pairing crossings across a strip), real form

`L1741.lemma1741` concludes `|S| ≤ ENNReal.ofReal RHS`. When `RHS < 0` that inequality only says
`|S| = 0`, whereas the printed `|S| ≤ RHS` (an inequality of real numbers) also gives `RHS ≥ 0`.
Here we prove the printed real form: under the hypotheses of Lemma 17.4.1, `|S|` is finite and
`|S| ≤ ∫_{−1/2}^{1/2} x_K(h) dh + ∫ p₁ dp₂` as real numbers (so in particular the right-hand
side is nonnegative).

The proof is that of `L1741.lemma1741` (repeated, since the bound `0 ≤ ∫ (x_K − σ)` over the
strip is internal to it): the section bound gives `|S| ≤ ∫_{strip} (x_K − σ)` with a nonnegative
integrand, and `σ ≤ 0` outside the strip gives `∫_{strip} (x_K − σ) ≤ RHS`.
-/

noncomputable section

namespace AngledSofa.Obtuse.L1741

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology Crossings
open scoped RealInnerProductSpace ENNReal NNReal

variable {θ : ℝ}

/-- **Lemma 17.4.1 (Pairing crossings across a strip)**, as printed, in real form. Under the
hypotheses of `lemma1741` (a cap `K` of full height with `θ ≥ 0`, `S ⊆ K` measurable, `p`
Lipschitz on `[a, b]` from `p₂(a) = 1/2` to `p₂(b) = −1/2`, and conditions (i)–(iii) at almost
every height), `|S|` is finite and
`|S| ≤ ∫_{−1/2}^{1/2} x_K(h) dh + ∫ₐᵇ p₁ p₂′ dt` as real numbers. In particular the right-hand
side is nonnegative. -/
theorem lemma1741_real (hθ : 0 ≤ θ) {K : Set ℝ²} (hK : IsCapII θ K) (hFH : IsFullHeight K)
    {S : Set ℝ²} (hSK : S ⊆ K) (hSm : MeasurableSet S) {a b : ℝ} (hab : a ≤ b)
    {p : ℝ → ℝ²} {C : ℝ≥0} (hp : LipschitzOnWith C p (Icc a b))
    (hpa : p a 1 = 1 / 2) (hpb : p b 1 = -(1 / 2))
    (hi : ∀ᵐ h, |h| < 1 / 2 → ∀ t ∈ crossings (fun t => p t 1) a b h,
      p t ∈ K ∧ ∀ z ∈ S, z 1 = h → p t 0 ≤ z 0)
    (hii : ∀ᵐ h, |h| < 1 / 2 → ∀ u ∈ crossings (fun t => p t 1) a b h,
      0 < deriv (fun t => p t 1) u →
        (∀ c ∈ crossings (fun t => p t 1) a b h, c < u → p c 0 ≤ p u 0) ∨
          (∀ c ∈ crossings (fun t => p t 1) a b h, u < c → p c 0 ≤ p u 0))
    (hiii : ∀ᵐ h, (1 / 2 < h → ∀ c ∈ crossings (fun t => p t 1) a b h,
        ∀ c' ∈ crossings (fun t => p t 1) a b h, c < c' → p c' 0 ≤ p c 0) ∧
      (h < -(1 / 2) → ∀ c ∈ crossings (fun t => p t 1) a b h,
        ∀ c' ∈ crossings (fun t => p t 1) a b h, c < c' → p c 0 ≤ p c' 0)) :
    volume S ≠ ⊤ ∧ (volume S).toReal ≤ (∫ h in (-(1 / 2))..(1 / 2), xK K h) +
      ∫ t in a..b, p t 0 * deriv (fun t => p t 1) t := by
  set q : ℝ → ℝ := fun t => p t 1 with hq
  set x : ℝ → ℝ := fun t => p t 0 with hx
  have hL1 : LipschitzOnWith C q (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    refine le_trans ?_ (hp.dist_le_mul s hs t ht)
    rw [Real.dist_eq, dist_eq_norm]
    have := PiLp.norm_apply_le (p s - p t) 1
    simpa [Real.norm_eq_abs] using this
  have hxc : ContinuousOn x (Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hp.continuousOn
  have hxint : IntegrableOn x (Icc a b) := hxc.integrableOn_Icc
  obtain ⟨hreg, hint, heq⟩ := Banach.indicatrix hL1 hab hxint (Z := ∅) measure_empty
  set σ : ℝ → ℝ := fun h => -∑ᶠ t ∈ crossings q a b h,
    x t * (SignType.sign (deriv q t) : ℝ) with hσ
  have hpc : ContinuousOn q (Icc a b) := hL1.continuousOn
  set f : ℝ → ℝ := fun h => xK K h - σ h with hf
  -- the section bound inside the strip
  have hin : ∀ᵐ h, h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      volume {z : ℝ | !₂[z, h] ∈ S} ≤ ENNReal.ofReal (f h) ∧ 0 ≤ f h := by
    filter_upwards [hreg, hi, hii] with h hh hhi hhii
    obtain ⟨⟨hfin, hreg'⟩, -⟩ := hh
    intro hstrip
    have habs : |h| < 1 / 2 := abs_lt.2 ⟨hstrip.1, hstrip.2⟩
    have hR : Pairing.Regular q a b h := ⟨hpc, hreg'⟩
    obtain ⟨c, hc, hσc⟩ := Pairing.pairing_strip hR hfin hab
      (by simp only [hq]; rw [hpa]; exact hstrip.2)
      (by simp only [hq]; rw [hpb]; exact hstrip.1) x (hhii habs)
    have hσc' : σ h ≤ x c := hσc
    obtain ⟨hcK, hcS⟩ := hhi habs c hc
    have hpc' : p c 1 = h := hc.2
    have hxc' : x c ≤ xK K h := by
      have := le_xK hK hcK; rwa [hpc'] at this
    have hsub : {z : ℝ | !₂[z, h] ∈ S} ⊆ Icc (x c) (xK K h) := by
      intro z hz
      have hzK := hSK hz
      refine ⟨?_, by simpa using le_xK hK hzK⟩
      have := hcS _ hz (by simp)
      simpa using this
    refine ⟨(measure_mono hsub).trans ?_, by simp only [hf]; linarith⟩
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by simp only [hf]; linarith)
  -- `σ ≤ 0` outside the strip
  have hout : ∀ᵐ h, h ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → σ h ≤ 0 := by
    filter_upwards [hreg, hiii] with h hh hh3
    obtain ⟨⟨hfin, hreg'⟩, -⟩ := hh
    intro hnot
    have hR : Pairing.Regular q a b h := ⟨hpc, hreg'⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · exact Pairing.pairing_below hR hfin (by simp only [hq]; rw [hpa]; linarith)
        (by simp only [hq]; rw [hpb]; exact hlo) x (hh3.2 hlo)
    · exact Pairing.pairing_above hR hfin (by simp only [hq]; rw [hpa]; exact hhi)
        (by simp only [hq]; rw [hpb]; linarith) x (hh3.1 hhi)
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
        have := hK.subset (hSK hz)
        simp only [Hc, mem_ofPred_eq] at this
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
        exact ⟨lt_of_le_of_ne this.1 (Ne.symm he.2), lt_of_le_of_ne this.2 he.1⟩
      rw [this, measure_empty]
  have hσint : Integrable σ := hint.neg
  have hxKint := integrableOn_xK hK hθ hFH
  have hfint : IntegrableOn f (Ioo (-(1 / 2) : ℝ) (1 / 2)) := hxKint.sub hσint.integrableOn
  have hfnn : 0 ≤ᵐ[volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))] f :=
    (ae_restrict_iff' measurableSet_Ioo).2 (hin.mono fun h hh hs => (hh hs).2)
  have hA : volume S ≤ ENNReal.ofReal (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) := by
    rw [volume_eq_lintegral_horizontal hSm,
      ofReal_integral_eq_lintegral_ofReal hfint hfnn, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_mono_ae hsec
  have hfI : 0 ≤ ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h := integral_nonneg_of_ae hfnn
  have hle : (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) ≤
      (∫ h in (-(1 / 2))..(1 / 2), xK K h) + ∫ t in a..b, x t * deriv q t := by
    have hcompl : ∫ h in (Ioo (-(1 / 2) : ℝ) (1 / 2))ᶜ, σ h ≤ 0 := by
      refine setIntegral_nonpos_ae measurableSet_Ioo.compl ?_
      filter_upwards [hout, hedge] with h hh he hnot
      refine hh fun hI => hnot ⟨lt_of_le_of_ne hI.1 (Ne.symm he.2), lt_of_le_of_ne hI.2 he.1⟩
    have hsplit := integral_add_compl (measurableSet_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)) hσint
    have hQ : (∫ h in (-(1 / 2))..(1 / 2), xK K h) + ∫ t in a..b, x t * deriv q t =
        (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), xK K h) - ∫ h, σ h := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      congr 1
      rw [hσ, integral_neg, neg_neg]
      exact heq
    rw [hQ, hf, integral_sub hxKint hσint.integrableOn]
    linarith
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA,
    (ENNReal.toReal_le_of_le_ofReal hfI hA).trans hle⟩

end AngledSofa.Obtuse.L1741
