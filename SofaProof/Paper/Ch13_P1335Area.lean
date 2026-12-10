import SofaProof.Paper.Ch13_P1335

/-!
# Proposition 13.3.5 (Assembly) for a balanced datum: the area (13.4)

Under the hypotheses `P1335.Hyp` (a balanced datum with `ρ_β ≥ 0`, `ℓ > 0`, (N1), (N2) and
`HeightGraph`; see `Ch13_P1335.lean`), the set `S = K \ (N ∪ b°)` of Definition 13.3.4 has area
`∫_0^θ ρ_β (1 + cos t) dt` (`Hyp.volume_sofa`).

The proof follows the area paragraph of Proposition 13.3.5, with horizontal slices in place of
Green's theorem:

1. The cap: the slice of `K` at a height `0 < y < 1` is `[c_β₁(r), M - c_β₁(r)]` for any time
   `0 < r ≤ θ` with `c_β₂(r) = y`, because `c_β` supports the cap (Lemma 13.3.3).  Only
   `ρ_β ≥ 0` is used, so `c_β₂` is merely non-increasing; the substitution `y = c_β₂(t)` is the
   one-dimensional change of variables for monotone maps, which needs no injectivity.
2. The niche: at a height `y < H` its slice is the open interval between `σ_L(y)` and
   `M - σ_L(y)`, and it is empty above; the substitutions `y = E_D₂(t)`, `y = q₂(t)` turn its
   length into time integrals.
3. Cavalieri's principle, and the identity of the area paragraph: an integration by parts in
   each of the three slice integrals, the balance law (13.3) and the half-width
   `ℓ = ∫ ρ_β cos t` (Lemma 13.3.2).
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono

set_option linter.unusedSectionVars false

/-- The left end of the slice of the cap at height `y`: `c_β₁` at a time `r ∈ (0, θ]` with
`c_β₂(r) = y`. -/
def capLeft (θ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Cb1 θ f (Function.invFunOn (Cb2 θ f) (Ioc 0 θ) y)

/-- The length of the slice of `S` at height `y`. -/
def sliceLen (θ φ ψ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * (Mid θ f / 2 - capLeft θ f y) -
    2 * (Ico 0 (Q2 θ f (θ / 2))).indicator (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y) y

theorem volume_Icc_sdiff_Ioo' {c d e g : ℝ} (hce : c ≤ e) (heg : e ≤ g) (hgd : g ≤ d) :
    volume (Icc c d \ Ioo e g) = ENNReal.ofReal ((d - c) - (g - e)) := by
  rw [measure_sdiff (Ioo_subset_Icc_self.trans (Icc_subset_Icc hce hgd))
    measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne, Real.volume_Icc, Real.volume_Ioo,
    ← ENNReal.ofReal_sub (d - c) (by linarith : (0 : ℝ) ≤ g - e)]

namespace Hyp

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : Hyp θ f f' φ ψ Sb)
include H

/-! ### Derivatives off the breaks -/

theorem dED2 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (Sb ∪ (fun r => θ - r) '' Sb)) :
    HasDerivAt (ED2 θ f) ((1 - rhoB θ φ ψ f r) * sin r) r := by
  obtain ⟨hfa, hgb⟩ := hasDerivAt_pair H.D.hd hr
  have h := ((lemma_13_2_4_c H.D.hs H.D.hf).2.2 hfa hgb).2.2.2
  rw [← H.D.hrho r hr]
  exact h

theorem dCb1 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (Sb ∪ (fun r => θ - r) '' Sb)) :
    HasDerivAt (Cb1 θ f) (-(rhoB θ φ ψ f r * cos r)) r := by
  have h := H.D.hasDerivAt_Cb1 hr
  rw [H.D.hrho r hr, mul_neg] at h
  exact h

theorem dCb2 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (Sb ∪ (fun r => θ - r) '' Sb)) :
    HasDerivAt (Cb2 θ f) (-(rhoB θ φ ψ f r * sin r)) r := by
  have h := H.D.hasDerivAt_Cb2 hr
  rw [H.D.hrho r hr, mul_neg] at h
  exact h

/-! ### The cap -/

theorem Cb2_zero : Cb2 θ f 0 = 1 := H.D.lemma_13_3_2.2.1.2
theorem Cb2_self : Cb2 θ f θ = 0 := H.D.lemma_13_3_2.2.2.2.1.2

theorem Cb1_zero : Cb1 θ f 0 = Q1 θ f (θ / 2) - ell θ f f' := H.D.lemma_13_3_2.2.1.1

theorem Cb2_anti : AntitoneOn (Cb2 θ f) (Icc 0 θ) := by
  intro a ha b hb hab
  have h := H.D.Cb_diff ha.1 hab hb.2 0 1
  have hle : ∫ r in a..b, rhoB θ φ ψ f r * (-cos r * 0 - sin r * 1) ≤ 0 := by
    refine integral_nonpos_Icc hab fun r hr => ?_
    have hr' : r ∈ Icc 0 θ := ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
    have := H.D.rhoB_nonneg_Icc H.hρ hr'
    have := sin_nonneg_of_nonneg_of_le_pi hr'.1 (hr'.2.trans H.hπ.le)
    nlinarith
  linarith

theorem image_Cb2 : Cb2 θ f '' Icc 0 θ = Icc 0 1 := by
  rw [(continuous_Cb2 (θ := θ) H.hf).continuousOn.image_Icc_of_antitoneOn H.h0.le H.Cb2_anti,
    H.Cb2_self, H.Cb2_zero]

/-- **The slices of the cap** (Lemma 13.3.3): for `0 < r ≤ θ`, the slice of `K` at the height
`c_β₂(r)` is `[c_β₁(r), M - c_β₁(r)]`. -/
theorem inCap_iff_of {r : ℝ} (hr : r ∈ Ioc 0 θ) (x : ℝ) :
    InCap θ f x (Cb2 θ f r) ↔ Cb1 θ f r ≤ x ∧ x ≤ Mid θ f - Cb1 θ f r := by
  set y := Cb2 θ f r
  have hrθ : r ∈ Icc 0 θ := ⟨hr.1.le, hr.2⟩
  have hy := H.D.Cb2_mem H.hρ hrθ
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr.1 (hr.2.trans_lt H.hπ)
  have hb : ∀ x t, bval θ f t x y = bval θ f t (Cb1 θ f r) (Cb2 θ f r) - (x - Cb1 θ f r) * sin t :=
    fun x t => by rw [bval_sub θ f t x y (Cb1 θ f r) (Cb2 θ f r), sub_self, zero_mul, add_zero]
  have key : ∀ x', (∀ t ∈ Icc 0 θ, bval θ f t x' y ≤ 0) ↔ Cb1 θ f r ≤ x' := fun x' => by
    constructor
    · intro h
      have := h r hrθ
      rw [hb, bval_Cb_self, zero_sub] at this
      nlinarith
    · intro h t ht
      rw [hb]
      have := H.D.cap_bval_Cb_le H.hρ hrθ ht
      have := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans H.hπ.le)
      nlinarith
  have hmir : (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0) ↔
      ∀ t ∈ Icc 0 θ, bval θ f t (Mid θ f - x) y ≤ 0 := by
    constructor
    · intro h t ht
      have := h (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [aval_eq_bval H.hf, sub_sub_cancel] at this
    · intro h t ht
      rw [aval_eq_bval H.hf]
      exact h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsplit : (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0 ∧ bval θ f t x y ≤ 0) ↔
      (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0) ∧ ∀ t ∈ Icc 0 θ, bval θ f t x y ≤ 0 :=
    ⟨fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩,
      fun h t ht => ⟨h.1 t ht, h.2 t ht⟩⟩
  rw [InCap, hsplit, hmir, key, key]
  constructor
  · rintro ⟨-, -, h1, h2⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨hy.1, hy.2, by linarith, h1⟩

/-- The left end of the cap slice does not depend on the time chosen. -/
theorem Cb1_eq_of_Cb2_eq {r r' : ℝ} (hr : r ∈ Ioc 0 θ) (hr' : r' ∈ Ioc 0 θ)
    (e : Cb2 θ f r = Cb2 θ f r') : Cb1 θ f r = Cb1 θ f r' := by
  have m : ∀ s ∈ Ioc 0 θ, InCap θ f (Cb1 θ f s) (Cb2 θ f s) := fun s hs =>
    H.D.inCap_Cb H.hρ H.hℓ0 ⟨hs.1.le, hs.2⟩
  have h1 := ((H.inCap_iff_of hr' _).1 (e ▸ m r hr)).1
  have h2 := ((H.inCap_iff_of hr _).1 (e.symm ▸ m r' hr')).1
  linarith

theorem exists_time {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : y ∈ Cb2 θ f '' Ioc 0 θ := by
  have : y ∈ Cb2 θ f '' Icc 0 θ := by rw [H.image_Cb2]; exact ⟨hy.1, hy.2.le⟩
  obtain ⟨r, hr, e⟩ := this
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => ?_, hr.2⟩, e⟩
  rw [← h, H.Cb2_zero] at e
  exact hy.2.ne e.symm

theorem capLeft_eq {r : ℝ} (hr : r ∈ Ioc 0 θ) : capLeft θ f (Cb2 θ f r) = Cb1 θ f r := by
  have hm : Cb2 θ f r ∈ Cb2 θ f '' Ioc 0 θ := ⟨r, hr, rfl⟩
  exact H.Cb1_eq_of_Cb2_eq (Function.invFunOn_mem hm) hr (Function.invFunOn_eq hm)

theorem inCap_iff {x y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    InCap θ f x y ↔ capLeft θ f y ≤ x ∧ x ≤ Mid θ f - capLeft θ f y := by
  obtain ⟨r, hr, rfl⟩ := H.exists_time hy
  rw [H.capLeft_eq hr]
  exact H.inCap_iff_of hr x

theorem capLeft_le {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    capLeft θ f y ≤ Q1 θ f (θ / 2) - ell θ f f' :=
  ((H.inCap_iff hy).1 (H.rect_inCap ⟨le_rfl, by linarith [H.hℓ]⟩ ⟨hy.1, hy.2.le⟩)).1

/-! ### The slices of `S` -/

theorem slice_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    {x : ℝ | !₂[x, y] ∈ sofa θ φ ψ f} =
      Icc (capLeft θ f y) (Mid θ f - capLeft θ f y) \
        {x | y < Q2 θ f (θ / 2) ∧ SigmaData.σL θ f φ ψ y < x ∧
          x < Mid θ f - SigmaData.σL θ f φ ψ y} := by
  ext x
  change pt x y ∈ sofa θ φ ψ f ↔ _
  rw [H.mem_sofa_iff, H.inCap_iff ⟨hy.1.le, hy.2⟩]
  simp only [Set.mem_sdiff, mem_Icc, mem_ofPred_eq]

theorem slice_volume {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    volume {x : ℝ | !₂[x, y] ∈ sofa θ φ ψ f} = ENNReal.ofReal (sliceLen θ φ ψ f y) := by
  rw [H.slice_eq hy, sliceLen]
  have hc := H.capLeft_le ⟨hy.1.le, hy.2⟩
  have hM := H.Mid_eq
  by_cases hH : y < Q2 θ f (θ / 2)
  · have hy' : y ∈ Ico 0 (Q2 θ f (θ / 2)) := ⟨hy.1.le, hH⟩
    have e : {x | y < Q2 θ f (θ / 2) ∧ SigmaData.σL θ f φ ψ y < x ∧
        x < Mid θ f - SigmaData.σL θ f φ ψ y} =
        Ioo (SigmaData.σL θ f φ ψ y) (Mid θ f - SigmaData.σL θ f φ ψ y) := by
      ext x; simp [hH]
    rw [e, indicator_of_mem hy']
    have h1 := H.σL_ge ⟨hy.1.le, hH.le⟩
    have h2 := H.σL_le ⟨hy.1.le, hH.le⟩
    rw [volume_Icc_sdiff_Ioo' (by linarith) (by linarith) (by linarith)]
    congr 1; ring
  · have e : {x | y < Q2 θ f (θ / 2) ∧ SigmaData.σL θ f φ ψ y < x ∧
        x < Mid θ f - SigmaData.σL θ f φ ψ y} = ∅ := by
      ext x; simp [hH]
    rw [e, sdiff_empty, Real.volume_Icc, indicator_of_notMem (fun h => hH h.2)]
    congr 1; ring

theorem sliceLen_nonneg {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ sliceLen θ φ ψ f y := by
  have hc := H.capLeft_le ⟨hy.1.le, hy.2⟩
  have hM := H.Mid_eq
  have := H.hℓ
  rw [sliceLen]
  by_cases hH : y < Q2 θ f (θ / 2)
  · rw [indicator_of_mem (show y ∈ Ico 0 (Q2 θ f (θ / 2)) from ⟨hy.1.le, hH⟩)]
    have := H.σL_ge ⟨hy.1.le, hH.le⟩
    linarith
  · rw [indicator_of_notMem (fun h => hH h.2)]
    linarith

/-! ### The substitutions -/

theorem cap_integral :
    IntegrableOn (fun y => Mid θ f / 2 - capLeft θ f y) (Icc 0 1) ∧
      ∫ y in Icc (0 : ℝ) 1, (Mid θ f / 2 - capLeft θ f y) =
        ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) := by
  set B := Sb ∪ (fun r => θ - r) '' Sb
  have hB : B.Countable := H.D.breaks_countable
  set s := Ioo 0 θ \ B
  have hs : MeasurableSet s := measurableSet_Ioo.diff hB.measurableSet
  have hss : s ⊆ Icc 0 θ := sdiff_subset.trans Ioo_subset_Icc_self
  have hf' : ∀ x ∈ s, HasDerivWithinAt (Cb2 θ f) (-(rhoB θ φ ψ f x * sin x)) s x := fun x hx =>
    (H.dCb2 hx).hasDerivWithinAt
  have hms : AntitoneOn (Cb2 θ f) s := H.Cb2_anti.mono hss
  have hae : (Cb2 θ f '' s : Set ℝ) =ᵐ[volume] Icc 0 1 := H.image_Cb2 ▸ image_diff_ae_eq hB
  set G := fun y => Mid θ f / 2 - capLeft θ f y
  have hGh : EqOn (fun x => (-(-(rhoB θ φ ψ f x * sin x))) • G (Cb2 θ f x))
      (fun x => rhoB θ φ ψ f x * (sin x * (Mid θ f / 2 - Cb1 θ f x))) s := fun x hx => by
    simp only [G, smul_eq_mul, neg_neg, H.capLeft_eq ⟨hx.1.1, hx.1.2.le⟩]; ring
  have hw : Continuous fun x => sin x * (Mid θ f / 2 - Cb1 θ f x) := by
    have := continuous_Cb1 (θ := θ) H.hf; fun_prop
  have hint : IntegrableOn (fun x => rhoB θ φ ψ f x * (sin x * (Mid θ f / 2 - Cb1 θ f x)))
      (Ioc 0 θ) :=
    (H.D.intervalIntegrable_rhoB_mul' hw ⟨le_rfl, H.h0.le⟩ ⟨H.h0.le, le_rfl⟩).1
  have hsI : s ⊆ Ioc 0 θ := sdiff_subset.trans Ioo_subset_Ioc_self
  constructor
  · rw [← integrableOn_congr_set_ae hae,
      integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn hs hf' hms]
    exact (hint.mono_set hsI).congr_fun hGh.symm hs
  · rw [← setIntegral_congr_set hae, integral_image_eq_integral_deriv_smul_of_antitoneOn hs hf' hms,
      setIntegral_congr_fun hs hGh, setIntegral_congr_set (Ioo_diff_ae_eq_Icc hB),
      intervalIntegral.integral_of_le H.h0.le, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring

theorem tail_integral :
    IntegrableOn (fun y => Mid θ f / 2 - ED1 θ f (SigmaData.xD θ f ψ y)) (Icc 0 (ED2 θ f ψ)) ∧
      ∫ y in Icc (0 : ℝ) (ED2 θ f ψ), (Mid θ f / 2 - ED1 θ f (SigmaData.xD θ f ψ y)) =
        ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) := by
  have hi : IntegrableOn (fun t => (1 - rhoB θ φ ψ f t) * sin t) (Icc 0 ψ) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (H.D.intervalIntegrable_one_sub_rhoB_mul continuous_sin ⟨le_rfl, H.h0.le⟩
      ⟨H.hψ.le, H.hψθ.le⟩).1
  have h := integral_subst_mono (h := ED2 θ f) (h' := fun t => (1 - rhoB θ φ ψ f t) * sin t)
    (g := fun t => Mid θ f / 2 - ED1 θ f t) H.D.breaks_countable H.hψ.le
    (continuous_ED2 H.hf).continuousOn
    (fun x hx hB => H.dED2 ⟨⟨hx.1, hx.2.trans H.hψθ⟩, hB⟩) H.hg.1
    (Continuous.continuousOn (by have := continuous_ED1 (θ := θ) H.hf; fun_prop)) hi
  rw [H.ED2_zero] at h
  exact h

theorem core_integral :
    IntegrableOn (fun y => Mid θ f / 2 - Q1 θ f (SigmaData.xQ θ f φ y))
        (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) ∧
      ∫ y in Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)), (Mid θ f / 2 - Q1 θ f (SigmaData.xQ θ f φ y)) =
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) := by
  have hQ := continuous_Q2 (θ := θ) H.hf
  have h := integral_subst_anti (B := ∅) (h := Q2 θ f)
    (h' := fun t => Ga θ f t * sin (θ - t) - Fa θ f t * sin t)
    (g := fun t => Mid θ f / 2 - Q1 θ f t) countable_empty H.m_lt_χ.le hQ.continuousOn
    (fun x _ _ => hasDerivAt_Q2 H.hs.ne' H.hf x) H.hg.2
    (Continuous.continuousOn (by have := continuous_Q1 (θ := θ) H.hf; fun_prop))
    (Continuous.integrableOn_Icc (by
      have := continuous_Ga (θ := θ) H.hf; have := continuous_Fa (θ := θ) H.hf; fun_prop))
  rw [← H.D.junction2] at h
  exact h

theorem niche_integral :
    IntegrableOn (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y) (Icc 0 (Q2 θ f (θ / 2))) ∧
      ∫ y in Icc (0 : ℝ) (Q2 θ f (θ / 2)), (Mid θ f / 2 - SigmaData.σL θ f φ ψ y) =
        (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) := by
  obtain ⟨hTi, hTv⟩ := H.tail_integral
  obtain ⟨hCi, hCv⟩ := H.core_integral
  set E := ED2 θ f ψ
  set Ht := Q2 θ f (θ / 2)
  set g := fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y
  have hgT : EqOn (fun y => Mid θ f / 2 - ED1 θ f (SigmaData.xD θ f ψ y)) g (Icc 0 E) :=
    fun y hy => by
      simp only [g, SigmaData.σL]; rw [if_pos (show y ≤ ED2 θ f ψ from hy.2)]
  have hgC : EqOn (fun y => Mid θ f / 2 - Q1 θ f (SigmaData.xQ θ f φ y)) g (Ioc E Ht) :=
    fun y hy => by
      simp only [g, SigmaData.σL]; rw [if_neg (not_le.2 (show ED2 θ f ψ < y from hy.1))]
  have hgTi : IntegrableOn g (Icc 0 E) := hTi.congr_fun hgT measurableSet_Icc
  have hgCi : IntegrableOn g (Ioc E Ht) :=
    (hCi.mono_set Ioc_subset_Icc_self).congr_fun hgC measurableSet_Ioc
  have hdisj : Disjoint (Icc 0 E) (Ioc E Ht) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1.2 h2.1
  have hunion := Icc_union_Ioc_eq_Icc H.E_pos.le H.E_lt_H.le
  refine ⟨by rw [← hunion]; exact hgTi.union hgCi, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hgTi hgCi,
    setIntegral_congr_fun measurableSet_Icc hgT.symm,
    setIntegral_congr_fun measurableSet_Ioc hgC.symm, ← integral_Icc_eq_integral_Ioc, hTv, hCv]

theorem integrableOn_sliceLen : IntegrableOn (sliceLen θ φ ψ f) (Ioo 0 1) := by
  have hc := (H.cap_integral.1.mono_set Ioo_subset_Icc_self).const_mul 2
  have hn := H.niche_integral.1
  have hind : IntegrableOn ((Ico 0 (Q2 θ f (θ / 2))).indicator
      (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y)) (Ioo 0 1) :=
    ((integrable_indicator_iff measurableSet_Ico).2 (hn.mono_set Ico_subset_Icc_self)).integrableOn
  exact hc.sub (hind.const_mul 2)

theorem integral_sliceLen :
    ∫ y in Ioo (0 : ℝ) 1, sliceLen θ φ ψ f y =
      2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t)) -
      2 * ((∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)) := by
  obtain ⟨hci, hcv⟩ := H.cap_integral
  obtain ⟨hni, hnv⟩ := H.niche_integral
  have hind : IntegrableOn ((Ico 0 (Q2 θ f (θ / 2))).indicator
      (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y)) (Ioo 0 1) :=
    ((integrable_indicator_iff measurableSet_Ico).2 (hni.mono_set Ico_subset_Icc_self)).integrableOn
  have e : Ioo (0 : ℝ) 1 ∩ Ico 0 (Q2 θ f (θ / 2)) = Ioo 0 (Q2 θ f (θ / 2)) := by
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans H.H_lt_one⟩, h1.le, h2⟩
  simp only [sliceLen]
  rw [integral_sub ((hci.mono_set Ioo_subset_Icc_self).const_mul 2) (hind.const_mul 2),
    integral_const_mul, integral_const_mul, setIntegral_indicator measurableSet_Ico, e,
    ← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo, hcv, hnv]

/-- **Cavalieri**: the area of `S` as an integral of slice lengths. -/
theorem volume_eq_integral_sliceLen :
    volume (sofa θ φ ψ f) = ENNReal.ofReal (∫ y in Ioo (0 : ℝ) 1, sliceLen θ φ ψ f y) := by
  rw [OnePhase.volume_eq_lintegral_horiz H.isClosed_sofa.measurableSet]
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ sofa θ φ ψ f}) =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (sliceLen θ φ ψ f y)) := by
    filter_upwards [ae_ne_real 0, ae_ne_real 1] with y hy0 hy1
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy, H.slice_volume hy]
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ sofa θ φ ψ f} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have := ((H.mem_sofa_iff x y).1 hx).1
        exact hy ⟨lt_of_le_of_ne this.1 (Ne.symm hy0), lt_of_le_of_ne this.2.1 hy1⟩
      rw [this, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal H.integrableOn_sliceLen
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun y hy =>
        H.sliceLen_nonneg hy))]

/-! ### The area identity (the area paragraph of Proposition 13.3.5)

The paper groups the boundary terms traced at the same time and measures them from `q(t)`.  In
slice form this is an integration by parts in each of the three slice integrals; writing
`z - O = (z - q) + (q - O)` with `O = (x₀, 0)`, the outer arc contributes `ρ_β (1 + w)` with
`w = (q - O) · u_β` (`wq`), the tail `-(1 - ρ_β) w`, and the core `F w` after symmetrization;
the balance law (13.3) cancels the `w` terms and leaves `ρ_β` and the half-width
`ℓ = ∫ ρ_β cos t` (Lemma 13.3.2). -/

theorem cb_id (t : ℝ) :
    -(Cb1 θ f t - Mid θ f / 2) * sin t + Cb2 θ f t * cos t = 1 + SliceHyp.wq θ f t := by
  simp only [SliceHyp.wq, Cb1, Q1, Cb2, Q2]
  linear_combination sin_sq_add_cos_sq t

theorem ed_id (t : ℝ) :
    (ED1 θ f t - Mid θ f / 2) * sin t - ED2 θ f t * cos t = -SliceHyp.wq θ f t := by
  simp only [SliceHyp.wq, ED1, ED2, Cb1, Q1, Cb2, Q2]; ring

theorem wq_sub (t : ℝ) :
    SliceHyp.wq θ f (θ - t) =
      (Q1 θ f t - Mid θ f / 2) * sin (θ - t) + Q2 θ f t * cos (θ - t) := by
  simp only [SliceHyp.wq, Q1_sub H.hs.ne' H.hf, Q2_sub H.hs.ne' H.hf]; ring

theorem continuous_wq : Continuous (SliceHyp.wq θ f) := by
  have := continuous_Q1 (θ := θ) H.hf
  have := continuous_Q2 (θ := θ) H.hf
  unfold SliceHyp.wq; fun_prop

theorem mem0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, H.h0.le⟩
theorem memθ : θ ∈ Icc 0 θ := ⟨H.h0.le, le_rfl⟩
theorem memχ : θ - φ ∈ Icc 0 θ := ⟨by linarith [H.m_lt_χ, H.h0], by linarith [H.hφ]⟩
theorem memψ : ψ ∈ Icc 0 θ := ⟨H.hψ.le, H.hψθ.le⟩

/-- The cap integral by parts. -/
theorem A_eq :
    ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) =
      1 / 2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * 1) +
      1 / 2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * SliceHyp.wq θ f t) +
      1 / 2 * (Mid θ f / 2 - Cb1 θ f 0) := by
  have hC1 := continuous_Cb1 (θ := θ) H.hf
  have hC2 := continuous_Cb2 (θ := θ) H.hf
  set kA := fun t => -(cos t * Cb2 θ f t) - (Cb1 θ f t - Mid θ f / 2) * sin t
  have hkA : Continuous kA := by simp only [kA]; fun_prop
  have hΦ := integral_eq_sub_off (F := fun t => (Cb1 θ f t - Mid θ f / 2) * Cb2 θ f t)
    (F' := fun t => rhoB θ φ ψ f t * kA t) H.D.breaks_countable H.h0.le (by fun_prop)
    (fun x hx hB => (((H.dCb1 ⟨hx, hB⟩).sub_const (Mid θ f / 2)).mul
      (H.dCb2 ⟨hx, hB⟩)).congr_deriv (by simp only [kA]; ring))
    (H.D.intervalIntegrable_rhoB_mul' hkA H.mem0 H.memθ)
  simp only [H.Cb2_self, H.Cb2_zero] at hΦ
  have ii := fun {w : ℝ → ℝ} (hw : Continuous w) =>
    H.D.intervalIntegrable_rhoB_mul' hw H.mem0 H.memθ
  have e : ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) =
      ∫ t in (0 : ℝ)..θ, (1 / 2 * (rhoB θ φ ψ f t * 1) +
        1 / 2 * (rhoB θ φ ψ f t * SliceHyp.wq θ f t) + 1 / 2 * (rhoB θ φ ψ f t * kA t)) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [kA]; linear_combination (rhoB θ φ ψ f t / 2) * H.cb_id t
  rw [e, intervalIntegral.integral_add (((ii continuous_const).const_mul
      _).add ((ii H.continuous_wq).const_mul _)) ((ii hkA).const_mul _),
    intervalIntegral.integral_add ((ii continuous_const).const_mul _)
      ((ii H.continuous_wq).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hΦ]
  ring

/-- The tail integral by parts. -/
theorem B_eq :
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      1 / 2 * (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * SliceHyp.wq θ f t) -
      1 / 2 * ((ED1 θ f ψ - Mid θ f / 2) * ED2 θ f ψ) := by
  have hE1 := continuous_ED1 (θ := θ) H.hf
  have hE2 := continuous_ED2 (θ := θ) H.hf
  set kB := fun t => cos t * ED2 θ f t + (ED1 θ f t - Mid θ f / 2) * sin t
  have hkB : Continuous kB := by simp only [kB]; fun_prop
  have ii := fun {w : ℝ → ℝ} (hw : Continuous w) =>
    H.D.intervalIntegrable_one_sub_rhoB_mul hw H.mem0 H.memψ
  have hΨ := integral_eq_sub_off (F := fun t => (ED1 θ f t - Mid θ f / 2) * ED2 θ f t)
    (F' := fun t => (1 - rhoB θ φ ψ f t) * kB t) H.D.breaks_countable H.hψ.le (by fun_prop)
    (fun x hx hB => (((H.D.hasDerivAt_ED1 ⟨⟨hx.1, hx.2.trans H.hψθ⟩, hB⟩).sub_const
      (Mid θ f / 2)).mul (H.dED2 ⟨⟨hx.1, hx.2.trans H.hψθ⟩, hB⟩)).congr_deriv
        (by simp only [kB]; ring))
    (ii hkB)
  simp only [H.ED2_zero, mul_zero, sub_zero] at hΨ
  have e : ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      ∫ t in (0 : ℝ)..ψ, (1 / 2 * ((1 - rhoB θ φ ψ f t) * SliceHyp.wq θ f t) -
        1 / 2 * ((1 - rhoB θ φ ψ f t) * kB t)) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [kB]; linear_combination (-(1 - rhoB θ φ ψ f t) / 2) * H.ed_id t
  rw [e, intervalIntegral.integral_sub ((ii H.continuous_wq).const_mul _)
      ((ii hkB).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hΨ]

/-- The core integral by parts, symmetrized. -/
theorem C_eq :
    ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
      1 / 2 * (∫ t in φ..(θ - φ), Fa θ f t * SliceHyp.wq θ f t) +
      1 / 2 * ((Q1 θ f (θ - φ) - Mid θ f / 2) * Q2 θ f (θ - φ)) := by
  have hQ1 := continuous_Q1 (θ := θ) H.hf
  have hQ2 := continuous_Q2 (θ := θ) H.hf
  have hF := continuous_Fa (θ := θ) H.hf
  have hG := continuous_Ga (θ := θ) H.hf
  have hw := H.continuous_wq
  set kL := fun t => (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t) * Q2 θ f t +
    (Q1 θ f t - Mid θ f / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t)
  have hkL : Continuous kL := by simp only [kL]; fun_prop
  have hΛ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (Q1 θ f t - Mid θ f / 2) * Q2 θ f t) (f' := kL)
    (fun x _ => (((hasDerivAt_Q1 H.hs.ne' H.hf x).sub_const (Mid θ f / 2)).mul
      (hasDerivAt_Q2 H.hs.ne' H.hf x)).congr_deriv (by simp only [kL]))
    (hkL.intervalIntegrable (θ / 2) (θ - φ))
  have hhalf : Q1 θ f (θ / 2) = Mid θ f / 2 := by rw [H.Mid_eq]; ring
  simp only [hhalf, sub_self, zero_mul, sub_zero] at hΛ
  have hk : Continuous fun t => Fa θ f t * SliceHyp.wq θ f t := by fun_prop
  have e : ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
      ∫ t in (θ / 2)..(θ - φ), (1 / 2 * (Fa θ f t * SliceHyp.wq θ f t +
        Fa θ f (θ - t) * SliceHyp.wq θ f (θ - t)) + 1 / 2 * kL t) :=
    intervalIntegral.integral_congr fun t _ => by
      rw [H.wq_sub t, ← Ga_eq]; simp only [kL, SliceHyp.wq]; ring
  have hk' : Continuous fun t => Fa θ f (θ - t) * SliceHyp.wq θ f (θ - t) :=
    hk.comp (continuous_const.sub continuous_id)
  rw [e, intervalIntegral.integral_add
      (((hk.intervalIntegrable _ _).add (hk'.intervalIntegrable _ _)).const_mul _)
      ((hkL.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    H.D.sym_sum (k := fun t => Fa θ f t * SliceHyp.wq θ f t) hk, hΛ]

/-- **The area identity**: the slice integrals give `∫_0^θ ρ_β (1 + cos t)`. -/
theorem area_identity :
    2 * (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t)) -
      2 * ((∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)) =
      ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * (1 + cos t) := by
  rw [H.A_eq, H.B_eq, H.C_eq, ← H.D.junction1, ← H.D.junction2]
  have hb := H.D.balance H.continuous_wq
  have hwt : ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * SliceHyp.wq θ f t =
      ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * SliceHyp.wq θ f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - φ)
      (H.D.intervalIntegrable_rhoB_mul' H.continuous_wq H.mem0 H.memχ)
      (H.D.intervalIntegrable_rhoB_mul' H.continuous_wq H.memχ H.memθ),
      H.D.integral_rhoB_tail, add_zero]
  have hl : Mid θ f / 2 - Cb1 θ f 0 = ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * cos t := by
    rw [H.Cb1_zero, H.Mid_eq, ell, H.D.integral_rhoBeta_mul]; ring
  have e : ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * (1 + cos t) =
      (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * 1) +
        ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * cos t := by
    rw [← intervalIntegral.integral_add
      (H.D.intervalIntegrable_rhoB_mul' continuous_const H.mem0 H.memθ)
      (H.D.intervalIntegrable_rhoB_mul' continuous_cos H.mem0 H.memθ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e, hwt, ← hl]
  linarith

/-- **The area formula (13.4)** (Proposition 13.3.5):
`|S| = ∫_0^θ ρ_β (1 + cos t) dt`. -/
theorem volume_sofa :
    volume (sofa θ φ ψ f) = ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * (1 + cos t)) := by
  rw [H.volume_eq_integral_sliceLen, H.integral_sliceLen, H.area_identity,
    H.D.integral_rhoBeta_mul]

end Hyp

end AngledSofa.Ch13.P1335
