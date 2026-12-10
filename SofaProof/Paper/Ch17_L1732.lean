import SofaProof.Obtuse.PatternII.AreaXi

/-!
# Lemma 17.3.2, the rightmost visit

**Lemma 17.3.2** (The rightmost visit and the surviving section). Let `K` be a cap of full
height and `ξ ≥ 0`. For `|h| < 1/2` let
`x_max(h) = max {q^ξ₁(t) : t ∈ [0, γ], q^ξ₂(t) = h}`.
(a) If `z ∈ H`, `|z₂| < 1/2` and `z₁ < x_max(z₂)`, then `z ∈ N_ξ(K)`. Hence
`A_ξ(K) ≤ ∫_{−1/2}^{1/2} (x_K − x_max)_+ dh`.
(b) Fix `0 < t < γ` with `|q^ξ₂(t)| < 1/2`. If `K ∖ W(t, q^ξ(t))` meets both edges of the strip,
then `q^ξ(t) ∈ K`. In particular, if `K ∖ N_ξ(K)` contains a point of each of the two lines
`z₂ = ±1/2`, then `K` satisfies `(C_ξ)`; that is, `x_max ≤ x_K` on `(−1/2, 1/2)`.

Already in the repository: the single-time pointwise step of (a) (`CrossingsXi.mem_nicheXi_of_lt`)
and both statements of (b) as far as `(C_ξ)` (`condCXi_at`, `condCXi_of`, `ReducedWidth.lean`;
`lem1732b` for `ξ = 0`). This file adds:

* `levelXi`, `xmaxXi`: the level set `{t ∈ [0, γ] : q^ξ₂(t) = h}` and `x_max(h)`.
* `levelXi_nonempty`, `isCompact_levelXi`, `levelXi_subset_Ioo`, `xmaxXi_spec`: for `|h| < 1/2`
  the level set is a nonempty compact subset of `(0, γ)` and the maximum is attained (proof of
  Lemma 17.3.2, first paragraph).
* `lem1732a_mem`: (a), first sentence, with `x_max` itself.
* `lem1732a_area`: (a), `A_ξ(K) ≤ ∫_{−1/2}^{1/2} (x_K − x_max)_+ dh`. The integral of the
  nonnegative function `(x_K − x_max)_+` is the lower Lebesgue integral `∫⁻` of
  `ENNReal.ofReal (x_K − x_max)`, which needs no measurability; it is at most every other
  integral of that function, so this is the printed bound in its strongest form.
* `condCXi_iff_xmax_le`: the last clause of (b), `(C_ξ)` holds if and only if `x_max ≤ x_K`
  on `(−1/2, 1/2)`.
* `lem1732b_full`: (b) assembled: the single-time statement, `(C_ξ)`, and `x_max ≤ x_K`.

Throughout `π/2 < θ < π` and `ξ ≥ 0`, as in Section 17.3.
-/

noncomputable section

namespace AngledSofa.Obtuse.L1732

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open AngledSofa.Obtuse.Crossings AngledSofa.Obtuse.CrossingsXi
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

/-- The level set `{t ∈ [0, γ] : q^ξ₂(t) = h}`. -/
def levelXi (K : Set ℝ²) (θ ξ h : ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 (π - θ) ∧ qXi K θ ξ t 1 = h}

/-- `x_max(h) = max {q^ξ₁(t) : t ∈ [0, γ], q^ξ₂(t) = h}` (Lemma 17.3.2). -/
def xmaxXi (K : Set ℝ²) (θ ξ h : ℝ) : ℝ :=
  sSup ((fun t => qXi K θ ξ t 0) '' levelXi K θ ξ h)

section Main

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
  {ξ : ℝ} (hξ : 0 ≤ ξ)
include h0 h1 hK hFH

theorem continuousOn_qXi (i : Fin 2) :
    ContinuousOn (fun t => qXi K θ ξ t i) (Icc 0 (π - θ)) := by
  obtain ⟨L, hL⟩ := lipI_qXi h0 h1 hK hFH ξ i
  exact hL.continuousOn

theorem isCompact_levelXi (h : ℝ) : IsCompact (levelXi K θ ξ h) := by
  have hcl : IsClosed (Icc 0 (π - θ) ∩ (fun t => qXi K θ ξ t 1) ⁻¹' {h}) :=
    (continuousOn_qXi h0 h1 hK hFH 1).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  exact isCompact_Icc.of_isClosed_subset hcl (fun t ht => ht.1)

include hξ

theorem levelXi_nonempty {h : ℝ} (hh : |h| < 1 / 2) : (levelXi K θ ξ h).Nonempty := by
  obtain ⟨hl, hr⟩ := abs_lt.1 hh
  have hγ : 0 ≤ π - θ := by linarith
  have := intermediate_value_Icc' hγ (continuousOn_qXi h0 h1 hK hFH (ξ := ξ) 1)
  rw [qXi_one_zero h0 h1 hK hFH, qXi_one_gamma h0 h1 hK hFH] at this
  obtain ⟨t, ht, e⟩ := this (show h ∈ Icc (-(1 / 2) - ξ) (1 / 2 + ξ) from
    ⟨by linarith, by linarith⟩)
  exact ⟨t, ht, e⟩

theorem levelXi_subset_Ioo {h : ℝ} (hh : |h| < 1 / 2) : levelXi K θ ξ h ⊆ Ioo 0 (π - θ) := by
  obtain ⟨hl, hr⟩ := abs_lt.1 hh
  rintro t ⟨ht, e⟩
  refine ⟨lt_of_le_of_ne ht.1 fun he => ?_, lt_of_le_of_ne ht.2 fun he => ?_⟩
  · subst he; rw [qXi_one_zero h0 h1 hK hFH] at e; linarith
  · rw [he, qXi_one_gamma h0 h1 hK hFH] at e; linarith

/-- For `|h| < 1/2` the maximum defining `x_max(h)` is attained at a time in `(0, γ)`, and it
bounds `q^ξ₁` on the level set. -/
theorem xmaxXi_spec {h : ℝ} (hh : |h| < 1 / 2) :
    (∃ t ∈ Ioo 0 (π - θ), qXi K θ ξ t 1 = h ∧ qXi K θ ξ t 0 = xmaxXi K θ ξ h) ∧
      ∀ t ∈ Icc 0 (π - θ), qXi K θ ξ t 1 = h → qXi K θ ξ t 0 ≤ xmaxXi K θ ξ h := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_levelXi h0 h1 hK hFH h).exists_isMaxOn
    (levelXi_nonempty h0 h1 hK hFH hξ hh)
    ((continuousOn_qXi h0 h1 hK hFH 0).mono fun s hs => hs.1)
  have hG : IsGreatest ((fun t => qXi K θ ξ t 0) '' levelXi K θ ξ h) (qXi K θ ξ t 0) :=
    ⟨⟨t, ht, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  have he : xmaxXi K θ ξ h = qXi K θ ξ t 0 := hG.csSup_eq
  refine ⟨⟨t, levelXi_subset_Ioo h0 h1 hK hFH hξ hh ht, ht.2, he.symm⟩, fun s hs e => ?_⟩
  rw [he]; exact hmax ⟨hs, e⟩

/-- **Lemma 17.3.2(a)**, first sentence: if `z ∈ H`, `|z₂| < 1/2` and `z₁ < x_max(z₂)`, then
`z ∈ N_ξ(K)`. -/
theorem lem1732a_mem {z : ℝ²} (hz : z ∈ Hc) (hz1 : |z 1| < 1 / 2)
    (hlt : z 0 < xmaxXi K θ ξ (z 1)) : z ∈ nicheXi K θ ξ := by
  obtain ⟨⟨t, ht, e1, e0⟩, -⟩ := xmaxXi_spec h0 h1 hK hFH hξ hz1
  exact mem_nicheXi_of_lt h0 h1 ht hz e1.symm (e0 ▸ hlt)

/-- **Lemma 17.3.2(a)**: `A_ξ(K) ≤ ∫_{−1/2}^{1/2} (x_K − x_max)_+ dh`. -/
theorem lem1732a_area :
    areaXi K θ ξ ≤
      ∫⁻ h in Ioo (-(1 / 2) : ℝ) (1 / 2), ENNReal.ofReal (xK K h - xmaxXi K θ ξ h) := by
  set S := K \ nicheXi K θ ξ
  rw [areaXi, volume_eq_lintegral_horizontal (measurableSet_sdiff_nicheXi hK ξ),
    ← lintegral_indicator measurableSet_Ioo]
  have hedge : ∀ᵐ h : ℝ, h ≠ 1 / 2 ∧ h ≠ -(1 / 2) := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (-(1 / 2) : ℝ)]
      with h h1' h2' using ⟨h1', h2'⟩
  refine lintegral_mono_ae ?_
  filter_upwards [hedge] with h he
  by_cases hstrip : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  · rw [indicator_of_mem hstrip]
    have hh : |h| < 1 / 2 := abs_lt.2 hstrip
    have hsub : {z : ℝ | !₂[z, h] ∈ S} ⊆ Icc (xmaxXi K θ ξ h) (xK K h) := by
      intro z hz
      obtain ⟨hzK, hzN⟩ := hz
      refine ⟨?_, by simpa using le_xK hK hzK⟩
      by_contra hlt
      rw [not_le] at hlt
      exact hzN (lem1732a_mem h0 h1 hK hFH hξ (hK.subset hzK) (by simpa using hh)
        (by simpa using hlt))
    exact (measure_mono hsub).trans (Real.volume_Icc).le
  · rw [indicator_of_notMem hstrip]
    have : {z : ℝ | !₂[z, h] ∈ S} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => hstrip ?_
      have := hK.subset hz.1
      simp only [Hc, mem_ofPred_eq] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      exact ⟨lt_of_le_of_ne this.1 (Ne.symm he.2), lt_of_le_of_ne this.2 he.1⟩
    rw [this, measure_empty]

/-- **Lemma 17.3.2(b)**, last clause: `(C_ξ)` holds if and only if `x_max ≤ x_K` on
`(−1/2, 1/2)`. -/
theorem condCXi_iff_xmax_le :
    CondCXi K θ ξ ↔ ∀ h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), xmaxXi K θ ξ h ≤ xK K h := by
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  constructor
  · intro hC h hh
    have hh' : |h| < 1 / 2 := abs_lt.2 hh
    obtain ⟨⟨t, ht, e1, e0⟩, -⟩ := xmaxXi_spec h0 h1 hK hFH hξ hh'
    have hq := hC t (Ioo_subset_Icc_self ht) (by rw [e1]; exact hh')
    have := le_xK hK hq
    rwa [e1, e0] at this
  · intro hle t ht hq
    set h := qXi K θ ξ t 1 with hhd
    have hI : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := abs_lt.1 hq
    have hq0 : qXi K θ ξ t 0 ≤ xK K h :=
      ((xmaxXi_spec h0 h1 hK hFH hξ hq).2 t ht rfl).trans (hle h hI)
    have hm := xK_mem hK hθ0 hFH (Ioo_subset_Icc_self hI)
    have := hK.sub_mem hθ0 hm (sub_nonneg.2 hq0)
    convert this using 1
    ext i; fin_cases i
    · simp
    · simp [hhd]

/-- **Lemma 17.3.2(b)**, assembled: the single-time statement (`condCXi_at`), and, when
`K ∖ N_ξ(K)` meets both lines `z₂ = ±1/2`, condition `(C_ξ)` (`condCXi_of`), equivalently
`x_max ≤ x_K` on `(−1/2, 1/2)`. -/
theorem lem1732b_full :
    (∀ t ∈ Ioo 0 (π - θ), |qXi K θ ξ t 1| < 1 / 2 → ∀ zp zm : ℝ²,
      zp ∈ K \ WII θ t (qXi K θ ξ t) → zp 1 = 1 / 2 →
      zm ∈ K \ WII θ t (qXi K θ ξ t) → zm 1 = -(1 / 2) → qXi K θ ξ t ∈ K) ∧
    (∀ zp zm : ℝ², zp ∈ K \ nicheXi K θ ξ → zp 1 = 1 / 2 →
      zm ∈ K \ nicheXi K θ ξ → zm 1 = -(1 / 2) →
      CondCXi K θ ξ ∧ ∀ h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), xmaxXi K θ ξ h ≤ xK K h) := by
  refine ⟨fun t ht hq zp zm hzp ezp hzm ezm => condCXi_at h0 h1 hK hξ ht hq hzp ezp hzm ezm,
    fun zp zm hzp ezp hzm ezm => ?_⟩
  have hC := condCXi_of h0 h1 hK hξ hzp ezp hzm ezm
  exact ⟨hC, (condCXi_iff_xmax_le h0 h1 hK hFH hξ).1 hC⟩

end Main

end AngledSofa.Obtuse.L1732
