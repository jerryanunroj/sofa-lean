import SofaProof.Acute.RotationReduction
import Sofa.Thm152

/-!
# Tools for the uniqueness theorem (Sections 12.4.2 and 12.5)

* `eq_of_isClosed_subset_of_volume_eq`: a closed subset of full area of a regularly closed set
  of finite area is the whole set. This is the step "every closed subset of `G_θ` of the same area
  equals `G_θ`" of Corollary 12.4.3.
* `lemma1242`: **Lemma 12.4.2**. A convex body in `{p₂ ≥ 0}`, minus the open region under a
  continuous graph that vanishes at its ends, is closed and regularly closed, if the open graph
  lies in the interior of the body.
* `e2Translate`, `e2Rot`, `e2Mirror`: the translations, rotations and mirrors as elements of
  `E(2)`.
* `hammersleyH_bounds_strict`, `one_div_sin_lt_hammersleyH`: the strict forms of the bounds
  `1/sin θ ≤ H(θ)`, `sec(θ/2) ≤ H(θ)` and `1/sin(θ − ω) ≤ H(θ)` of Lemma 11.1.1. They exclude
  rotations `ω ≤ 0` for sofas of area at least `H(θ)` (Theorem 12.5.1, "Reduction to a full
  turn").
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Recovery of a regularly closed set -/

/-- A closed subset `C` of a regularly closed set `Z` of finite area, with the same area, is `Z`. -/
theorem eq_of_isClosed_subset_of_volume_eq {Z C : Set ℝ²} (hZ : closure (interior Z) = Z)
    (hZf : volume Z ≠ ∞) (hC : IsClosed C) (hCZ : C ⊆ Z) (hv : volume C = volume Z) :
    C = Z := by
  refine hCZ.antisymm fun z hz => ?_
  by_contra hzC
  rw [← hZ] at hz
  obtain ⟨w, hwU, hwI⟩ := mem_closure_iff.1 hz Cᶜ hC.isOpen_compl hzC
  have hU : IsOpen (interior Z ∩ Cᶜ) := isOpen_interior.inter hC.isOpen_compl
  have hpos : 0 < volume (interior Z ∩ Cᶜ) := hU.measure_pos volume ⟨w, hwI, hwU⟩
  have hsub : interior Z ∩ Cᶜ ⊆ Z \ C := fun x hx => ⟨interior_subset hx.1, hx.2⟩
  have h0 : volume (Z \ C) = 0 := by
    rw [measure_sdiff hCZ hC.measurableSet.nullMeasurableSet (ne_top_of_le_ne_top hZf
      (measure_mono hCZ)), hv, tsub_self]
  exact (measure_mono hsub).trans_eq h0 |>.not_gt hpos

/-! ## Lemma 12.4.2 -/

theorem pt_eta (p : ℝ²) : pt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

/-- **Lemma 12.4.2.** Let `K ⊆ {p₂ ≥ 0}` be a closed convex set with interior points, and let
`Y : [x_L, x_R] → [0, ∞)` be continuous with `Y(x_L) = Y(x_R) = 0` and `Y > 0` on `(x_L, x_R)`.
If the open graph `Σ°` lies in `int K`, then `S = K \ D_f`, with
`D_f = {x_L < x < x_R, 0 ≤ y < Y(x)}`, is closed and `S = cl(int S)`. -/
theorem lemma1242 {K : Set ℝ²} {Y : ℝ → ℝ} {xL xR : ℝ} (hK : IsClosed K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hfan : ∀ p ∈ K, 0 ≤ p 1) (hxLR : xL < xR)
    (hY : ContinuousOn Y (Icc xL xR)) (hYL : Y xL = 0) (hYR : Y xR = 0)
    (hgr : ∀ x ∈ Ioo xL xR, pt x (Y x) ∈ interior K) :
    IsClosed (K \ {p | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)}) ∧
      closure (interior (K \ {p | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)})) =
        K \ {p | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)} := by
  set Df := {p : ℝ² | p 0 ∈ Ioo xL xR ∧ 0 ≤ p 1 ∧ p 1 < Y (p 0)} with hDf
  set S := K \ Df with hS
  -- the open region under the graph, without the floor
  set U := {p : ℝ² | p 0 ∈ Ioo xL xR ∧ p 1 < Y (p 0)} with hU
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun p hp => by
    have hYa : ContinuousAt Y (p 0) := hY.continuousAt (Icc_mem_nhds hp.1.1 hp.1.2)
    have h1 : ∀ᶠ q in 𝓝 p, q 0 ∈ Ioo xL xR :=
      hc0.continuousAt.eventually (isOpen_Ioo.mem_nhds hp.1)
    have hp2 : p 1 < Y (p 0) := hp.2
    have hcont : ContinuousAt (fun q : ℝ² => q 1 - Y (q 0)) p :=
      hc1.continuousAt.sub (ContinuousAt.comp (g := Y) (f := fun q : ℝ² => q 0) hYa
        hc0.continuousAt)
    have h2 : ∀ᶠ q in 𝓝 p, q 1 - Y (q 0) < 0 :=
      hcont.eventually (Iio_mem_nhds (show p 1 - Y (p 0) < 0 by linarith))
    filter_upwards [h1, h2] with q a b
    exact ⟨a, by linarith⟩
  have hSU : S = K \ U := by
    ext p
    simp only [hS, hDf, hU, Set.mem_sdiff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, fun ⟨a, b⟩ => h ⟨a, hfan p hp, b⟩⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, fun hh => h ⟨hh.1, hh.2.2⟩⟩
  have hSc : IsClosed S := by rw [hSU]; exact hK.sdiff hUo
  refine ⟨hSc, ?_⟩
  -- the closed region `D_b`
  set Db := {p : ℝ² | p 0 ∈ Icc xL xR ∧ 0 ≤ p 1 ∧ p 1 ≤ Y (p 0)} with hDb
  have hDbc : IsClosed Db := by
    have hpre : IsClosed ((fun p : ℝ² => p 0) ⁻¹' Icc xL xR) := isClosed_Icc.preimage hc0
    have h1 : IsClosed ({p : ℝ² | 0 ≤ p 1}) := isClosed_le continuous_const hc1
    have h2 := ContinuousOn.preimage_isClosed_of_isClosed
      (f := fun p : ℝ² => Y (p 0) - p 1) (s := (fun p : ℝ² => p 0) ⁻¹' Icc xL xR)
      (t := Ici 0) ((hY.comp hc0.continuousOn fun p hp => hp).sub hc1.continuousOn) hpre
      isClosed_Ici
    have e : Db = ((fun p : ℝ² => p 0) ⁻¹' Icc xL xR ∩
        (fun p : ℝ² => Y (p 0) - p 1) ⁻¹' Ici 0) ∩ {p : ℝ² | 0 ≤ p 1} := by
      ext p
      simp only [hDb, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq, sub_nonneg]
      tauto
    rw [e]; exact h2.inter h1
  set O := interior K \ Db with hO
  have hOo : IsOpen O := isOpen_interior.sdiff hDbc
  have hOS : O ⊆ S := fun p hp => ⟨interior_subset hp.1, fun h => hp.2
    ⟨Ioo_subset_Icc_self h.1, h.2.1, h.2.2.le⟩⟩
  have hOi : O ⊆ interior S := hOo.subset_interior_iff.2 hOS
  have hKcl : closure (interior K) = K := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hKi, hK.closure_eq]
  -- points of `K` off `D_b`
  have hA : ∀ p ∈ K, p ∉ Db → p ∈ closure O := by
    intro p hp hpD
    rw [_root_.mem_closure_iff]
    intro V hV hpV
    have hp' : p ∈ closure (interior K) := by rw [hKcl]; exact hp
    obtain ⟨w, ⟨hwV, hwD⟩, hwI⟩ :=
      _root_.mem_closure_iff.1 hp' (V ∩ Dbᶜ) (hV.inter hDbc.isOpen_compl) ⟨hpV, hpD⟩
    exact ⟨w, hwV, hwI, hwD⟩
  -- points of the open graph
  have hB : ∀ x ∈ Ioo xL xR, pt x (Y x) ∈ closure O := by
    intro x hx
    have hint := hgr x hx
    have ht : Tendsto (fun δ : ℝ => pt x (Y x + δ)) (𝓝[>] 0) (𝓝 (pt x (Y x))) := by
      have : Continuous fun δ : ℝ => pt x (Y x + δ) :=
        (continuous_pt_right x).comp (continuous_const.add continuous_id)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), pt x (Y x + δ) ∈ interior K :=
      (ht.eventually (isOpen_interior.mem_nhds hint))
    filter_upwards [hev, self_mem_nhdsWithin] with δ h1 h2
    refine ⟨h1, fun h => ?_⟩
    have := h.2.2
    simp only [pt_one, pt_zero] at this
    exact absurd this (not_le.2 (by linarith [mem_Ioi.1 h2]))
  -- the two ends of the graph
  have hE : ∀ e ∈ Icc xL xR, Y e = 0 → pt e 0 ∈ closure O := by
    intro e heI hYe
    have hne : (𝓝[Ioo xL xR] e).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hxLR.ne]; exact heI
    have hYt : Tendsto Y (𝓝[Ioo xL xR] e) (𝓝 0) := by
      rw [← hYe]
      exact ((hY e heI).mono Ioo_subset_Icc_self).tendsto
    have ht : Tendsto (fun x => pt x (Y x)) (𝓝[Ioo xL xR] e) (𝓝 (pt e 0)) := by
      have h1 : Tendsto (fun x : ℝ => x) (𝓝[Ioo xL xR] e) (𝓝 e) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      exact (continuous_pt.tendsto (e, 0)).comp (h1.prodMk_nhds hYt)
    exact isClosed_closure.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => hB x hx)
  -- conclusion
  refine (closure_minimal interior_subset hSc).antisymm fun p hp => ?_
  refine closure_mono hOi ?_
  by_cases hpD : p ∈ Db
  · obtain ⟨h1, h2, h3⟩ := hpD
    have hpDf : p ∉ Df := hp.2
    rcases eq_or_lt_of_le h1.1 with h0 | h0
    · have : Y (p 0) = 0 := by rw [← h0, hYL]
      have hp1 : p 1 = 0 := by linarith
      rw [← pt_eta p, ← h0, hp1]
      exact hE xL ⟨le_rfl, hxLR.le⟩ hYL
    rcases eq_or_lt_of_le h1.2 with h4 | h4
    · have : Y (p 0) = 0 := by rw [h4, hYR]
      have hp1 : p 1 = 0 := by linarith
      rw [← pt_eta p, h4, hp1]
      exact hE xR ⟨hxLR.le, le_rfl⟩ hYR
    have hp1 : p 1 = Y (p 0) := by
      by_contra hne
      exact hpDf ⟨⟨h0, h4⟩, h2, lt_of_le_of_ne h3 hne⟩
    rw [← pt_eta p, hp1]
    exact hB (p 0) ⟨h0, h4⟩
  · exact hA p hp.1 hpD

/-! ## Rigid motions as elements of `E(2)` -/

/-- The translation `p ↦ p + q`. -/
def e2Translate (q : ℝ²) : E(2) := AffineIsometryEquiv.constVAdd ℝ ℝ² q

theorem coe_e2Translate (q : ℝ²) : ⇑(e2Translate q) = fun p => p + q := by
  funext p; simp [e2Translate, add_comm]

/-- The rotation `rot φ`. -/
def e2Rot (φ : ℝ) : E(2) := (rotL φ).toAffineIsometryEquiv

theorem coe_e2Rot (φ : ℝ) : ⇑(e2Rot φ) = rot φ := by
  funext p; simp [e2Rot]

/-- The mirror `Sofa.mirror ω`. -/
def e2Mirror (ω : ℝ) : E(2) := (mirrorL ω).toAffineIsometryEquiv

theorem coe_e2Mirror (ω : ℝ) : ⇑(e2Mirror ω) = mirror ω := by
  funext p; simp [e2Mirror]

/-! ## Strict Hammersley bounds -/

/-- `1/sin θ < H(θ)` and `sec(θ/2) < H(θ)` for `0 < θ ≤ π/2`. -/
theorem hammersleyH_bounds_strict {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    1 / sin θ < hammersleyH θ ∧ 1 / cos (θ / 2) < hammersleyH θ := by
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hz0 : 0 < θ - sin θ * cos θ := sub_pos.2 (sin_mul_cos_lt hθ0)
  have hB : 0 < sin θ ^ 2 / (θ - sin θ * cos θ) := by positivity
  have hH : hammersleyH θ = θ + cos θ / sin θ + sin θ ^ 2 / (θ - sin θ * cos θ) := rfl
  have hJ : 2 / π * θ ≤ sin θ := mul_le_sin hθ0.le hθ1
  have hcb : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  have h2pi : 1 / 2 < 2 / π := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hkey : 1 ≤ θ * sin θ + cos θ := by nlinarith [mul_le_mul_of_nonneg_left hJ hθ0.le]
  have hA : 1 / sin θ ≤ θ + cos θ / sin θ := by
    have e : θ + cos θ / sin θ = (θ * sin θ + cos θ) / sin θ := by field_simp
    rw [e]; exact div_le_div_of_nonneg_right hkey hs0.le
  have h1 : 1 / sin θ < hammersleyH θ := by rw [hH]; linarith
  -- `cos(θ/2) ≥ cos(π/4) > 2/3`, so `sec(θ/2) < 3/2`, while `H(θ) ≥ 3/2`
  have hc2 : 2 / 3 < cos (θ / 2) := by
    have h1 : cos (π / 4) ≤ cos (θ / 2) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_pi_div_four] at h1
    have h2 : (4 / 3 : ℝ) < √2 := by
      rw [show (4 / 3 : ℝ) = √((4 / 3) ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsec : 1 / cos (θ / 2) < 3 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hH32 := (hammersleyH_bounds hθ0 hθ1)
  -- `H(θ) ≥ 3/2` from the proof of `hammersleyH_bounds`
  have hz1 : θ - sin θ * cos θ ≤ 8 / 5 := by
    have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
    nlinarith [mul_nonneg hs0.le hc0]
  have hC : 5 * sin θ ^ 2 / 8 ≤ sin θ ^ 2 / (θ - sin θ * cos θ) := by
    rw [div_le_div_iff₀ (by norm_num) hz0]
    nlinarith [sq_nonneg (sin θ)]
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hD : 3 / 2 ≤ 1 / sin θ + 5 * sin θ ^ 2 / 8 := by
    have hcube : 0 ≤ (sin θ - 9 / 10) ^ 2 * (sin θ + 9 / 5) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    rw [div_add' _ _ _ hs0.ne', le_div_iff₀ hs0]
    nlinarith
  exact ⟨h1, by rw [hH] at *; linarith⟩

/-- `1/sin(θ − ω) < H(θ)` for `(θ − π)/2 < ω ≤ 0` (Lemma 11.1.1, strict form). -/
theorem one_div_sin_lt_hammersleyH {θ ω : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hω0 : ω ≤ 0)
    (hω1 : (θ - π) / 2 < ω) : 1 / sin (θ - ω) < hammersleyH θ := by
  have hpi := pi_pos
  obtain ⟨hb1, hb2⟩ := hammersleyH_bounds_strict hθ0 hθ1
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rcases le_or_gt (θ - ω) (π / 2) with hle | hlt
  · have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith : θ ≤ θ - ω)
    exact (one_div_le_one_div_of_le hs0 h).trans_lt hb1
  · have h : cos (θ / 2) ≤ sin (θ - ω) := by
      rw [← sin_pi_sub (θ - ω), ← sin_pi_div_two_sub]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    exact (one_div_le_one_div_of_le hc2 h).trans_lt hb2

end AngledSofa.Acute
