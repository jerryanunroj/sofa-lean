import SofaProof.Paper.Ch13_T1345
import SofaProof.Obtuse.PatternI.W2092GRegThree
import SofaProof.ThreeSofa.Volume
import SofaProof.ThreeSofa.Connected
import SofaProof.Paper.Ch13_L1344
import SofaProof.Paper.Ch13_L1333
import SofaProof.Acute.Hallway

/-!
# The sofa `S = K \ (N ∪ b°)` of Definition 13.3.4 for the three-phase datum, without `G(0) ≥ 0`

This file is the topological half of `theorem_13_4_5_full` (`Ch13_T1345Full`). The repository's
earlier route (`Ch13_T1345.theorem_13_4_5`) proved that `G_θ = threePhaseSofa θ t₁` is a moving
sofa through the swept-niche identity (`ThreeSofa.SweptNiche`), and that needs `G(0) ≥ 0`.
Here we follow Remark 13.4.6 and the proof of Proposition 13.3.5 instead:

* the niche `N` together with the open base `b°` is described height by height, as the open
  interval between the two points `(Ln(y), y)` and `(2x₀ - Ln(y), y)` of `Σ` at each height
  `0 ≤ y < H` (`Obtuse.PatternI.nicheOf (Ln θ t₁) (Hn θ t₁) (2 * x0 θ t₁)`); this replaces the
  interior of the Jordan curve `Σ ∪ b` (the two agree: `Hyp.p1335_sofa_eq3` and
  `theorem_13_4_5_jordan` in `Ch13_T1345J.lean`, with the in-repo Jordan curve theorem);
* `S := K \ (N ∪ b°)` (`sofa`); only the inclusion "every open wedge above the floor lies in
  `N ∪ b°`" is needed (`Hyp.wedge_niche`), and it is proved as in "Which side of the arc?":
  an open set `Uo` whose trace on the upper half-plane is `N ∪ b°`, a closure argument through
  (N2) (`Hyp.mem_Uo_of_closure`, `Hyp.subset_Uo`), the phase-I wedges located through their
  floor intercept `E_D(0)₁ + tan(t/2)/2` (`Hyp.base_I`), the core wedges linked through a
  continuous family of interior points (`coreMid`, `Hyp.coreMid_Uo`), and reflection for the
  last phase.  No sign of `G(0)` enters;
* `S ⊆ G_θ` (`Hyp.sofa_subset`), `S` is compact, connected (`Hyp.isConnected_sofa`), has area
  `∫₀^ψ ρ (1 + cos)` by horizontal slices (`Hyp.volume_sofa`), and is a pattern-I moving sofa
  (`Hyp.patternI`).

The hypotheses `h1 h1' h2` are (T1) and (T2); `hW : 1 - sin ψ ≤ (sin t₁)/2` follows from (T3)
(`ThreeSofa.Hyp.one_sub_sin_psi_le_of_T3`).
-/

noncomputable section

namespace AngledSofa.ThreeSofa.Valid3

open Real Set Filter Topology
open AngledSofa.FiveSofa (pt pt_zero pt_one continuous_pt)

set_option linter.unusedSectionVars false

/-- The left niche boundary `Ln`, extended by constants outside `[0, H]`. -/
def Lne (θ t₁ y : ℝ) : ℝ := Ln θ t₁ (max 0 (min y (Hn θ t₁)))

/-- An open set of the plane whose trace on the closed upper half-plane is the open niche
together with the open base (`nicheOf`). -/
def Uo (θ t₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 < Hn θ t₁ ∧ Lne θ t₁ (p 1) < p 0 ∧ p 0 < 2 * x0 θ t₁ - Lne θ t₁ (p 1)}

/-- A convex combination of two points of a wedge lies in the wedge. -/
theorem inWedge_segment {θ : ℝ} {f : ℝ → ℝ} {t x y x' y' s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : FiveSofa.InWedge θ f t x y) (h' : FiveSofa.InWedge θ f t x' y') :
    FiveSofa.InWedge θ f t ((1 - s) * x + s * x') ((1 - s) * y + s * y') := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  have e1 : FiveSofa.aval θ f t ((1 - s) * x + s * x') ((1 - s) * y + s * y') =
      (1 - s) * FiveSofa.aval θ f t x y + s * FiveSofa.aval θ f t x' y' := by
    simp only [FiveSofa.aval]; ring
  have e2 : FiveSofa.bval θ f t ((1 - s) * x + s * x') ((1 - s) * y + s * y') =
      (1 - s) * FiveSofa.bval θ f t x y + s * FiveSofa.bval θ f t x' y' := by
    simp only [FiveSofa.bval]; ring
  have key : ∀ a a' : ℝ, a < -1 → a' < -1 → (1 - s) * a + s * a' < -1 := fun a a' h h' => by
    rcases le_total a a' with hle | hle
    · nlinarith [hs.1, hs.2]
    · nlinarith [hs.1, hs.2]
  exact ⟨by rw [e1]; exact key _ _ ha ha', by rw [e2]; exact key _ _ hb hb'⟩

namespace Hyp

variable {θ t₁ : ℝ} (H : ThreeSofa.Hyp θ t₁) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
  (h2 : T2 θ t₁)
include H h1 h1' h2

theorem Hn_pos : 0 < Hn θ t₁ := (H.qy_psi_pos h1).trans_le (H.qy_psi_le_Hn h1 h1' h2)

theorem continuous_Lne : Continuous (Lne θ t₁) := by
  have hc := H.continuousOn_Ln h1 h1' h2
  have hH := (Hn_pos H h1 h1' h2).le
  have hp : Continuous fun y => max 0 (min y (Hn θ t₁)) := by fun_prop
  exact hc.comp_continuous hp fun y => ⟨le_max_left _ _, max_le hH (min_le_right _ _)⟩

omit h1 h1' h2 in
theorem Lne_eq {y : ℝ} (hy : y ∈ Icc 0 (Hn θ t₁)) : Lne θ t₁ y = Ln θ t₁ y := by
  simp only [Lne, min_eq_left hy.2, max_eq_right hy.1]

theorem isOpen_Uo : IsOpen (Uo θ t₁) := by
  have hL := continuous_Lne H h1 h1' h2
  have c0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
  exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt (hL.comp c1) c0).inter
    (isOpen_lt c0 (continuous_const.sub (hL.comp c1))))

theorem closure_Uo_subset : closure (Uo θ t₁) ⊆
    {p | p 1 ≤ Hn θ t₁ ∧ Lne θ t₁ (p 1) ≤ p 0 ∧ p 0 ≤ 2 * x0 θ t₁ - Lne θ t₁ (p 1)} := by
  have hL := continuous_Lne H h1 h1' h2
  have c0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
  refine closure_minimal (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ?_
  exact (isClosed_le c1 continuous_const).inter ((isClosed_le (hL.comp c1) c0).inter
    (isClosed_le c0 (continuous_const.sub (hL.comp c1))))

/-- The reflection of a point outside the swept set at a height `y` is outside it. -/
theorem refl_not_mem {y z : ℝ} (hz : z ∉ wS θ t₁ y) : 2 * x0 θ t₁ - z ∉ wS θ t₁ y := fun h => hz (by
  have := H.wS_reflect h
  rwa [show 2 * x0 θ t₁ - (2 * x0 θ t₁ - z) = z by ring] at this)

/-- **A point of a wedge above the floor that is a limit of points of `Uo` is in `Uo`.**  The
boundary of `Uo` above the floor is `Σ` (the two halves `x = Ln(y)`, `x = 2x₀ - Ln(y)` meeting at
the apex `(x₀, H)`), which misses every wedge by (N2). -/
theorem mem_Uo_of_closure {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ closure (Uo θ t₁))
    (hy : 0 ≤ p 1) (hw : p 0 ∈ wS θ t₁ (p 1)) : p ∈ Uo θ t₁ := by
  obtain ⟨hH, hl, hr⟩ := closure_Uo_subset H h1 h1' h2 hp
  have hyI : p 1 ∈ Icc 0 (Hn θ t₁) := ⟨hy, hH⟩
  rw [Lne_eq H hyI] at hl hr
  have hn := H.Ln_not_mem h1 h1' h2 hyI
  have hn' := refl_not_mem H h1 h1' h2 hn
  have hl' : Ln θ t₁ (p 1) < p 0 := lt_of_le_of_ne hl fun e => hn (e ▸ hw)
  have hr' : p 0 < 2 * x0 θ t₁ - Ln θ t₁ (p 1) := lt_of_le_of_ne hr fun e => hn' (e ▸ hw)
  refine ⟨lt_of_le_of_ne hH fun e => ?_, by rw [Lne_eq H hyI]; exact hl',
    by rw [Lne_eq H hyI]; exact hr'⟩
  rw [e, H.Ln_top h1 h1' h2] at hl' hr'
  linarith

/-- **A preconnected set of wedge points above the floor that meets `Uo` lies in `Uo`.** -/
theorem subset_Uo {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPreconnected C)
    (hW : ∀ p ∈ C, 0 ≤ p 1 ∧ p 0 ∈ wS θ t₁ (p 1)) (hne : (C ∩ Uo θ t₁).Nonempty) :
    C ⊆ Uo θ t₁ :=
  hC.subset_of_closure_inter_subset (isOpen_Uo H h1 h1' h2) hne fun p hp =>
    mem_Uo_of_closure H h1 h1' h2 hp.1 (hW p hp.2).1 (hW p hp.2).2

/-- Two points of one wedge, both above the floor: if one is in `Uo`, so is the other. -/
theorem mem_Uo_of_link {t x y x' y' : ℝ} (ht : t ∈ Icc 0 θ) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hw : FiveSofa.InWedge θ (threePhaseArm θ t₁) t x y)
    (hw' : FiveSofa.InWedge θ (threePhaseArm θ t₁) t x' y') (hU : pt x y ∈ Uo θ t₁) :
    pt x' y' ∈ Uo θ t₁ := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s => pt ((1 - s) * x + s * x') ((1 - s) * y + s * y') with hg
  have hgc : Continuous g := continuous_pt (by fun_prop) (by fun_prop)
  have hC : IsPreconnected (g '' Icc 0 1) := isPreconnected_Icc.image _ hgc.continuousOn
  have hsub := subset_Uo H h1 h1' h2 hC (fun p hp => by
    obtain ⟨s, hs, rfl⟩ := hp
    simp only [hg, pt_zero, pt_one]
    refine ⟨by nlinarith [hs.1, hs.2], t, ht, inWedge_segment hs hw hw'⟩)
    ⟨pt x y, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hg]⟩, hU⟩
  have := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  simpa [hg] using this


/-! ### The base point of a phase-I wedge -/

omit h1 h1' h2 in
/-- `E_D₁ = c_β₁(0) + (sin t)/2` on phase I, where `ρ_β = 1/2`. -/
theorem ex_I {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ t₁) : ex θ t₁ t = cx θ t₁ 0 + sin t / 2 := by
  have e : ∫ r in (0 : ℝ)..t, rho θ t₁ r * cos r = ∫ r in (0 : ℝ)..t, 1 / 2 * cos r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le h0] at hr
    simp only [H.rho_I (hr.2.trans ht)]
  rw [ex, cx, e, intervalIntegral.integral_const_mul, integral_cos, sin_zero, H.cx_zero]
  ring

/-- `Ln(0) = c_β₁(0) = E_D₁(0)`. -/
theorem Ln_zero : Ln θ t₁ 0 = cx θ t₁ 0 := by
  obtain ⟨τ, hτ, hey, hLn⟩ := H.Ln_tail h1 h1' h2 ⟨le_rfl, (H.qy_psi_pos h1).le⟩
  have hτ0 : τ = 0 := (H.ey_strictMono h1 h1' h2).injOn hτ ⟨le_rfl, H.psi_pos.le⟩
    (hey.trans H.ey_zero.symm)
  rw [hLn, hτ0, H.ex_zero]

/-- **A wedge of phase I that reaches the floor meets `Uo` on the floor** (proof of
Proposition 13.3.5: the inner `β`-line of `W(t)`, `0 < t ≤ φ`, is tangent to the circular arc
`E_D(t) = E_D(0) + (sin t, 1 - cos t)/2` and meets the floor at `E_D(0)₁ + tan(t/2)/2`, a point
of the open base). -/
theorem base_I (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ t₁)
    (hq : 0 < qy θ t₁ t) :
    ∃ x, FiveSofa.InWedge θ (threePhaseArm θ t₁) t x 0 ∧ pt x 0 ∈ Uo θ t₁ := by
  have h0 := H.θ_pos
  have hπ := H.lt
  have htψ : t ≤ θ - t₁ := by linarith [H.t1_lt]
  have htI : t ∈ Ioo 0 θ := ⟨ht0, by linarith [H.t1_lt]⟩
  have htπ : t < π / 2 := by linarith [H.t1_lt_pi_div_two]
  set f := threePhaseArm θ t₁
  set L := FiveSofa.Lw θ f t 0 with hLdef
  set R := FiveSofa.Rw θ f t 0
  have hLR : L < R := FiveSofa.Lw_lt_Rw h0 hπ htI hq
  have hL : L = ex θ t₁ t + (0 - ey θ t₁ t) * cos t / sin t :=
    FiveSofa.Lw_eq_of_bval h0 hπ htI (H.bW_ED_self ht0.le htψ) 0
  rw [H.ey_I_nn ht0.le ht, ex_I H ht0.le ht] at hL
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], htπ⟩
  have hc1 : cos t < 1 := by
    have := sin_sq_add_cos_sq t
    nlinarith
  have hL0 : cx θ t₁ 0 < L := by
    rw [hL]
    have e : sin t / 2 + (0 - (1 - cos t) / 2) * cos t / sin t = (1 - cos t) / (2 * sin t) := by
      field_simp
      linear_combination sin_sq_add_cos_sq t
    rw [add_assoc, e]
    have : 0 < (1 - cos t) / (2 * sin t) := div_pos (by linarith) (by linarith)
    linarith
  have hLe : L < ex θ t₁ t := by
    rw [hL, ex_I H ht0.le ht]
    have : 0 < (1 - cos t) / 2 * cos t / sin t := div_pos (mul_pos (by linarith) hc) hs
    have e : (0 - (1 - cos t) / 2) * cos t / sin t = -((1 - cos t) / 2 * cos t / sin t) := by ring
    rw [e]
    linarith
  have hex := H.ex_le_x0 h1 h1' h2 ht0.le htψ
  have hcx := H.cx0_le_x0 h1 h1' h2 hW
  have hLn0 := Ln_zero H h1 h1' h2
  have hn := H.Ln_not_mem h1 h1' h2 ⟨le_rfl, (Hn_pos H h1 h1' h2).le⟩
  have hn' := refl_not_mem H h1 h1' h2 hn
  set m := (L + R) / 2
  have hmw : FiveSofa.InWedge θ f t m 0 :=
    (FiveSofa.inWedge_iff_slice h0 hπ htI m 0).2 ⟨by simp only [m]; linarith,
      by simp only [m]; linarith⟩
  have hmR : m < 2 * x0 θ t₁ - Ln θ t₁ 0 := by
    by_contra hle
    push Not at hle
    refine hn' ⟨t, Ioo_subset_Icc_self htI, (FiveSofa.inWedge_iff_slice h0 hπ htI _ 0).2
      ⟨?_, ?_⟩⟩
    · rw [hLn0]; linarith
    · simp only [m] at hle; linarith
  have hH := Hn_pos H h1 h1' h2
  refine ⟨m, hmw, ?_⟩
  simp only [Uo, mem_ofPred_eq, pt_zero, pt_one]
  rw [Lne_eq H ⟨le_rfl, hH.le⟩, hLn0]
  rw [hLn0] at hmR
  exact ⟨hH, by simp only [m]; linarith, hmR⟩

/-! ### The core wedges -/

omit h1' h2 in
theorem qy_core_pos {κ : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁)) : 0 < qy θ t₁ κ := by
  have hq := H.qy_psi_pos h1
  rcases le_total κ (θ / 2) with h | h
  · have := (H.qy_strictMono_mid h1).monotoneOn ⟨le_rfl, H.t1_lt.le⟩ ⟨hκ.1, h⟩ hκ.1
    rw [← H.qy_sym t₁] at this
    linarith
  · have := (H.qy_strictAnti h1).antitoneOn ⟨h, hκ.2⟩ ⟨by linarith [H.t1_lt], le_rfl⟩ hκ.2
    linarith

/-- The point of `W(κ)` at half the apex height, midway between the two walls. -/
def coreMid (θ t₁ κ : ℝ) : ℝ :=
  (FiveSofa.Lw θ (threePhaseArm θ t₁) κ (qy θ t₁ κ / 2) +
    FiveSofa.Rw θ (threePhaseArm θ t₁) κ (qy θ t₁ κ / 2)) / 2

omit h1 h1' h2 in
theorem continuousOn_coreMid : ContinuousOn (coreMid θ t₁) (Icc t₁ (θ - t₁)) := by
  have hQ1 : Continuous (FiveSofa.Q1 θ (threePhaseArm θ t₁)) := H.continuous_qx
  have hQ2 : Continuous (FiveSofa.Q2 θ (threePhaseArm θ t₁)) := H.continuous_qy
  have hqy : Continuous (qy θ t₁) := H.continuous_qy
  have hs : ∀ κ ∈ Icc t₁ (θ - t₁), sin κ ≠ 0 := fun κ hκ =>
    (sin_pos_of_pos_of_lt_pi (by linarith [hκ.1, H.t1_pos]) (by linarith [hκ.2, H.psi_lt_pi])).ne'
  have hs' : ∀ κ ∈ Icc t₁ (θ - t₁), sin (θ - κ) ≠ 0 := fun κ hκ =>
    (sin_pos_of_pos_of_lt_pi (by linarith [hκ.2, H.t1_pos]) (by linarith [hκ.1, H.lt,
      H.t1_pos])).ne'
  unfold coreMid FiveSofa.Lw FiveSofa.Rw
  refine ContinuousOn.div_const (ContinuousOn.add (hQ1.continuousOn.add ?_)
    (hQ1.continuousOn.sub ?_)) 2
  · exact ContinuousOn.div (Continuous.continuousOn (by fun_prop)) continuous_sin.continuousOn hs
  · exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) hs'

theorem coreMid_mem {κ : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁)) :
    FiveSofa.InWedge θ (threePhaseArm θ t₁) κ (coreMid θ t₁ κ) (qy θ t₁ κ / 2) := by
  have hq := qy_core_pos H h1 hκ
  have hκI : κ ∈ Ioo 0 θ := ⟨by linarith [hκ.1, H.t1_pos], by linarith [hκ.2, H.t1_pos]⟩
  have hLR := FiveSofa.Lw_lt_Rw (f := threePhaseArm θ t₁) H.θ_pos H.lt hκI
    (y := qy θ t₁ κ / 2) (by change qy θ t₁ κ / 2 < qy θ t₁ κ; linarith)
  exact (FiveSofa.inWedge_iff_slice H.θ_pos H.lt hκI _ _).2 ⟨by unfold coreMid; linarith,
    by unfold coreMid; linarith⟩

theorem coreMid_half : coreMid θ t₁ (θ / 2) = x0 θ t₁ := by
  unfold coreMid FiveSofa.Lw FiveSofa.Rw
  rw [show θ - θ / 2 = θ / 2 by ring]
  change (qx θ t₁ (θ / 2) + _ + (qx θ t₁ (θ / 2) - _)) / 2 = _
  rw [H.qx_half]
  ring

/-- `Ln(y) < x₀` below the apex. -/
theorem Ln_lt_x0 {y : ℝ} (hy : y ∈ Ico 0 (Hn θ t₁)) : Ln θ t₁ y < x0 θ t₁ :=
  lt_of_le_of_ne (H.Ln_le_x0 h1 h1' h2 ⟨hy.1, hy.2.le⟩) fun e =>
    H.Ln_not_mem h1 h1' h2 ⟨hy.1, hy.2.le⟩ (e ▸ H.x0_mem hy.2)

/-- **The core wedges all meet `Uo`** (proof of Proposition 13.3.5: along the core the apex is
on the open arc of `Σ`, the wedges vary continuously, and `W(θ/2)` contains the axis below the
apex). -/
theorem coreMid_Uo {κ : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁)) :
    pt (coreMid θ t₁ κ) (qy θ t₁ κ / 2) ∈ Uo θ t₁ := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun κ => pt (coreMid θ t₁ κ) (qy θ t₁ κ / 2) with hg
  have hgc : ContinuousOn g (Icc t₁ (θ - t₁)) := by
    have h := continuousOn_coreMid H
    have hq := H.continuous_qy
    simp only [hg, pt]
    fun_prop
  have hC : IsPreconnected (g '' Icc t₁ (θ - t₁)) := isPreconnected_Icc.image _ hgc
  have hm : θ / 2 ∈ Icc t₁ (θ - t₁) := ⟨H.t1_lt.le, by linarith [H.t1_lt]⟩
  have hH := Hn_pos H h1 h1' h2
  have hmU : g (θ / 2) ∈ Uo θ t₁ := by
    simp only [hg, Uo, mem_ofPred_eq, pt_zero, pt_one, coreMid_half H h1 h1' h2]
    have hy : Hn θ t₁ / 2 ∈ Icc 0 (Hn θ t₁) := ⟨by linarith, by linarith⟩
    change Hn θ t₁ / 2 < Hn θ t₁ ∧ Lne θ t₁ (Hn θ t₁ / 2) < x0 θ t₁ ∧
      x0 θ t₁ < 2 * x0 θ t₁ - Lne θ t₁ (Hn θ t₁ / 2)
    rw [Lne_eq H hy]
    have := Ln_lt_x0 H h1 h1' h2 ⟨hy.1, by linarith⟩
    exact ⟨by linarith, this, by linarith⟩
  have hsub := subset_Uo H h1 h1' h2 hC (fun p hp => by
    obtain ⟨κ', hκ', rfl⟩ := hp
    simp only [hg, pt_zero, pt_one]
    exact ⟨by linarith [qy_core_pos H h1 hκ'], κ', ⟨by linarith [hκ'.1, H.t1_pos],
      by linarith [hκ'.2, H.t1_pos]⟩, coreMid_mem H h1 h1' h2 hκ'⟩) ⟨_, ⟨θ / 2, hm, rfl⟩, hmU⟩
  exact hsub ⟨κ, hκ, rfl⟩

/-! ### Every wedge above the floor lies in `Uo` -/

theorem wedge_Uo_left (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) {t x y : ℝ} (ht : t ∈ Icc 0 θ)
    (htψ : t ≤ θ - t₁) (hy : 0 ≤ y) (hw : FiveSofa.InWedge θ (threePhaseArm θ t₁) t x y) :
    pt x y ∈ Uo θ t₁ := by
  have h0 := H.θ_pos
  have hπ := H.lt
  have hf := H.continuous_arm
  rcases ht.1.eq_or_lt with h | ht0
  · exact absurd hw (FiveSofa.not_inWedge_ends h0 hπ hf (Or.inl h.symm) hy)
  have hq : y < qy θ t₁ t := FiveSofa.lt_Q2_of_inWedge h0 hπ ht hw
  rcases le_total t t₁ with h | h
  · obtain ⟨x', hw', hU⟩ := base_I H h1 h1' h2 hW ht0 h (by linarith)
    exact mem_Uo_of_link H h1 h1' h2 ht le_rfl hy hw' hw hU
  · have hκ : t ∈ Icc t₁ (θ - t₁) := ⟨h, htψ⟩
    exact mem_Uo_of_link H h1 h1' h2 ht (by linarith [qy_core_pos H h1 hκ]) hy
      (coreMid_mem H h1 h1' h2 hκ) hw (coreMid_Uo H h1 h1' h2 hκ)

/-- **Every open wedge above the floor lies in `Uo`** (Proposition 13.3.5, "Which side of the
arc?"), for every `t ∈ [0, θ]`.  No sign of `G(0)` is used. -/
theorem wedge_Uo (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) {t x y : ℝ} (ht : t ∈ Icc 0 θ)
    (hy : 0 ≤ y) (hw : FiveSofa.InWedge θ (threePhaseArm θ t₁) t x y) : pt x y ∈ Uo θ t₁ := by
  rcases le_total t (θ - t₁) with h | h
  · exact wedge_Uo_left H h1 h1' h2 hW ht h hy hw
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hw' : FiveSofa.InWedge θ (threePhaseArm θ t₁) (θ - t) (2 * x0 θ t₁ - x) y := by
      change aW θ (threePhaseArm θ t₁) (θ - t) (2 * mid θ (threePhaseArm θ t₁) - x) y < -1 ∧
        bW θ (threePhaseArm θ t₁) (θ - t) (2 * mid θ (threePhaseArm θ t₁) - x) y < -1
      rw [aW_reflect H.continuous_arm, bW_reflect H.continuous_arm]
      exact ⟨hw.2, hw.1⟩
    have := wedge_Uo_left H h1 h1' h2 hW ht' (by linarith [H.t1_lt]) hy hw'
    simp only [Uo, mem_ofPred_eq, pt_zero, pt_one] at this ⊢
    exact ⟨this.1, by linarith [this.2.2], by linarith [this.2.1]⟩

/-- **Every open wedge above the floor lies in `N ∪ b°`**, the niche cut out by `Σ` and the
open base, described height by height (`nicheOf`). -/
theorem wedge_niche (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) {t x y : ℝ} (ht : t ∈ Icc 0 θ)
    (hy : 0 ≤ y) (hw : FiveSofa.InWedge θ (threePhaseArm θ t₁) t x y) :
    pt x y ∈ Obtuse.PatternI.nicheOf (Ln θ t₁) (Hn θ t₁) (2 * x0 θ t₁) := by
  have h := wedge_Uo H h1 h1' h2 hW ht hy hw
  simp only [Uo, mem_ofPred_eq, pt_zero, pt_one] at h
  have hyI : y ∈ Icc 0 (Hn θ t₁) := ⟨hy, h.1.le⟩
  rw [Lne_eq H hyI] at h
  simp only [Obtuse.PatternI.nicheOf, mem_ofPred_eq, pt_zero, pt_one]
  exact ⟨hy, h⟩


end Hyp

/-! ## The sofa `S = K \ (N ∪ b°)` of Definition 13.3.4 -/

/-- **The set `S` of Definition 13.3.4** for the three-phase datum: the cap `K` of Lemma 13.3.3
(the part of the strip inside every outer wall) minus the open niche `N` and the open base
`b°`.  The niche is described height by height: at a height `0 ≤ y < H` it is the open interval
between the two points `(Ln(y), y)` and `(2x₀ - Ln(y), y)` of `Σ` (`Valid3.Hyp.sigma_slice` in `Ch13_T1345Full`), and it
is empty at heights `y ≥ H`; at `y = 0` that interval is the open base `b°`. -/
def sofa (θ t₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  FiveSofa.cap θ (threePhaseArm θ t₁) \ Obtuse.PatternI.nicheOf (Ln θ t₁) (Hn θ t₁) (2 * x0 θ t₁)

namespace Hyp

variable {θ t₁ : ℝ} (H : ThreeSofa.Hyp θ t₁) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
  (h2 : T2 θ t₁)
include H h1 h1' h2

/-- **The slices of `S`**. -/
theorem mem_sofa_iff (x y : ℝ) :
    !₂[x, y] ∈ sofa θ t₁ ↔ (0 ≤ y ∧ y ≤ 1) ∧
      (Lc θ t₁ y ≤ x ∧ x ≤ 2 * x0 θ t₁ - Lc θ t₁ y) ∧
      ¬ (y < Hn θ t₁ ∧ Ln θ t₁ y < x ∧ x < 2 * x0 θ t₁ - Ln θ t₁ y) := by
  simp only [sofa, Set.mem_sdiff, FiveSofa.cap, Obtuse.PatternI.nicheOf, mem_ofPred_eq,
    FiveSofa.InCap]
  constructor
  · rintro ⟨⟨hy0, hy1, hc⟩, hn⟩
    exact ⟨⟨hy0, hy1⟩, (H.cap_iff ⟨hy0, hy1⟩ h1 h1' h2).1 hc, fun h => hn ⟨hy0, h⟩⟩
  · rintro ⟨⟨hy0, hy1⟩, hc, hn⟩
    exact ⟨⟨hy0, hy1, (H.cap_iff ⟨hy0, hy1⟩ h1 h1' h2).2 hc⟩, fun h => hn h.2⟩

variable (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2)
include hW

/-- **`S` lies in every hallway**: `S ⊆ G_θ = threePhaseSofa θ t₁` (Proposition 13.3.5). -/
theorem sofa_subset : sofa θ t₁ ⊆ threePhaseSofa θ t₁ := by
  intro p hp
  rw [threePhaseSofa, FiveSofa.mem_sofaOfArm_iff' H.θ_pos H.sin_ne H.continuous_arm]
  refine ⟨hp.1, fun t ht hw => hp.2 ?_⟩
  have := wedge_niche H h1 h1' h2 hW ht hp.1.1 hw
  rwa [show pt (p 0) (p 1) = p from Obtuse.PatternI.pt_eta' p] at this

omit hW in
theorem sofa_eq_diff_Uo : sofa θ t₁ = FiveSofa.cap θ (threePhaseArm θ t₁) \ Uo θ t₁ := by
  ext p
  simp only [sofa, Set.mem_sdiff, Obtuse.PatternI.nicheOf, Uo, mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun ⟨hH, hl, hr⟩ => hn ⟨hc.1, hH, ?_, ?_⟩⟩
    · rwa [Lne_eq H ⟨hc.1, hH.le⟩] at hl
    · rwa [Lne_eq H ⟨hc.1, hH.le⟩] at hr
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun ⟨h0, hH, hl, hr⟩ => hn ⟨hH, ?_, ?_⟩⟩
    · rwa [Lne_eq H ⟨h0, hH.le⟩]
    · rwa [Lne_eq H ⟨h0, hH.le⟩]

omit hW in
theorem isClosed_sofa : IsClosed (sofa θ t₁) := by
  rw [sofa_eq_diff_Uo H h1 h1' h2]
  exact (Ch13.BalancedDatum.isCompact_cap H.balancedDatum).isClosed.sdiff
    (isOpen_Uo H h1 h1' h2)

omit hW in
theorem isCompact_sofa : IsCompact (sofa θ t₁) :=
  (Ch13.BalancedDatum.isCompact_cap H.balancedDatum).of_isClosed_subset
    (isClosed_sofa H h1 h1' h2) Set.sdiff_subset

omit hW in
theorem sofa_reflect {x y : ℝ} (h : !₂[x, y] ∈ sofa θ t₁) :
    !₂[2 * x0 θ t₁ - x, y] ∈ sofa θ t₁ := by
  rw [mem_sofa_iff H h1 h1' h2] at h ⊢
  obtain ⟨hy, ⟨ha, hb⟩, hn⟩ := h
  exact ⟨hy, ⟨by linarith, by linarith⟩, fun ⟨c1, c2, c3⟩ => hn ⟨c1, by linarith, by linarith⟩⟩

omit hW in
theorem Lc_cy' {r : ℝ} (hr : r ∈ Icc 0 (θ - t₁)) : Lc θ t₁ (cy θ t₁ r) = cx θ t₁ r := by
  rw [Lc, (H.cy_strictAnti h1 h1' h2).injOn.leftInvOn_invFunOn hr]

theorem top_mem : !₂[x0 θ t₁, 1] ∈ sofa θ t₁ := by
  rw [mem_sofa_iff H h1 h1' h2]
  have hL1 : Lc θ t₁ 1 = cx θ t₁ 0 := by
    have := Lc_cy' H h1 h1' h2 ⟨le_rfl, H.psi_pos.le⟩
    rwa [H.cy_zero] at this
  have := H.cx0_le_x0 h1 h1' h2 hW
  have := H.Hn_lt_one h1 h1' h2
  exact ⟨⟨zero_le_one, le_rfl⟩, by rw [hL1]; constructor <;> linarith, fun h => by linarith [h.1]⟩

/-- A point of `S` left of the axis is joined to `(x₀, 1)` inside `S`. -/
theorem exists_conn_left {x y : ℝ} (hm : !₂[x, y] ∈ sofa θ t₁) (hx : x ≤ x0 θ t₁) :
    ∃ C ⊆ sofa θ t₁, IsPreconnected C ∧ !₂[x, y] ∈ C ∧ !₂[x0 θ t₁, 1] ∈ C := by
  have hm' := (mem_sofa_iff H h1 h1' h2 x y).1 hm
  obtain ⟨hy, ⟨hLx, hxR⟩, hn⟩ := hm'
  obtain ⟨σ, hσ, hσy, hσL⟩ := H.Lc_spec h1 h1' h2 hy
  have hHn := H.Hn_le_one h1 h1' h2
  have hc0x := H.cx0_le_x0 h1 h1' h2 hW
  have hL1 : Lc θ t₁ 1 = cx θ t₁ 0 := by
    have := Lc_cy' H h1 h1' h2 ⟨le_rfl, H.psi_pos.le⟩
    rwa [H.cy_zero] at this
  set A := (fun s => (!₂[s, y] : EuclideanSpace ℝ (Fin 2))) '' Icc (Lc θ t₁ y) x
  set B := (fun r => (!₂[cx θ t₁ r, cy θ t₁ r] : EuclideanSpace ℝ (Fin 2))) '' Icc 0 σ
  set D := (fun s => (!₂[s, 1] : EuclideanSpace ℝ (Fin 2))) '' Icc (cx θ t₁ 0) (x0 θ t₁)
  have hA : IsPreconnected A := isPreconnected_Icc.image _
    (continuous_vec2 continuous_id continuous_const).continuousOn
  have hB : IsPreconnected B := isPreconnected_Icc.image _
    (continuous_vec2 H.continuous_cx H.continuous_cy).continuousOn
  have hD : IsPreconnected D := isPreconnected_Icc.image _
    (continuous_vec2 continuous_id continuous_const).continuousOn
  have hAB : (!₂[Lc θ t₁ y, y] : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ B :=
    ⟨⟨_, ⟨le_rfl, hLx⟩, rfl⟩, ⟨σ, ⟨hσ.1, le_rfl⟩,
      show !₂[cx θ t₁ σ, cy θ t₁ σ] = _ by rw [hσy, hσL]⟩⟩
  have hBD : (!₂[cx θ t₁ 0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ B ∩ D :=
    ⟨⟨0, ⟨le_rfl, hσ.1⟩, show !₂[cx θ t₁ 0, cy θ t₁ 0] = _ by rw [H.cy_zero]⟩,
      ⟨_, ⟨le_rfl, hc0x⟩, rfl⟩⟩
  refine ⟨A ∪ B ∪ D, ?_, (hA.union _ hAB.1 hAB.2 hB).union _ (Or.inr hBD.1) hBD.2 hD,
    Or.inl (Or.inl ⟨x, ⟨hLx, le_rfl⟩, rfl⟩), Or.inr ⟨x0 θ t₁, ⟨hc0x, le_rfl⟩, rfl⟩⟩
  rintro p ((⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩)
  · rw [mem_sofa_iff H h1 h1' h2]
    refine ⟨hy, ⟨hs.1, by linarith [hs.2]⟩, fun ⟨c1, c2, c3⟩ => hn ⟨c1, by linarith [hs.2], ?_⟩⟩
    linarith [hs.2]
  · have hr' : r ∈ Icc 0 (θ - t₁) := ⟨hr.1, hr.2.trans hσ.2⟩
    have hcy : cy θ t₁ r ∈ Icc (0 : ℝ) 1 := by
      rw [← H.image_cy h1 h1' h2]; exact ⟨r, hr', rfl⟩
    have hcx := H.cx_le_cx0 h1 h1' h2 hW hr'.1 hr'.2
    rw [mem_sofa_iff H h1 h1' h2, Lc_cy' H h1 h1' h2 hr']
    refine ⟨hcy, ⟨le_rfl, by linarith⟩, fun ⟨c1, c2, c3⟩ => ?_⟩
    have := H.cx0_le_Ln h1 h1' h2 hW ⟨hcy.1, c1.le⟩
    linarith
  · rw [mem_sofa_iff H h1 h1' h2, hL1]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨hs.1, by linarith [hs.2]⟩, fun ⟨c1, _, _⟩ => by linarith⟩

/-- **`S` is connected** (Proposition 13.3.5). -/
theorem isConnected_sofa : IsConnected (sofa θ t₁) := by
  refine ⟨⟨_, top_mem H h1 h1' h2 hW⟩, isPreconnected_of_forall (!₂[x0 θ t₁, 1]) fun p hp => ?_⟩
  rw [eq_vec2 p] at hp ⊢
  rcases le_or_gt (p 0) (x0 θ t₁) with hx | hx
  · obtain ⟨C, hC, hCc, hpC, h0C⟩ := exists_conn_left H h1 h1' h2 hW hp hx
    exact ⟨C, hC, h0C, hpC, hCc⟩
  · have hp' := sofa_reflect H h1 h1' h2 hp
    obtain ⟨C, hC, hCc, hpC, h0C⟩ := exists_conn_left H h1 h1' h2 hW hp' (by linarith)
    set R := fun q : EuclideanSpace ℝ (Fin 2) =>
      (!₂[2 * x0 θ t₁ - q 0, q 1] : EuclideanSpace ℝ (Fin 2))
    have hRc : Continuous R := by simp only [R]; fun_prop
    refine ⟨R '' C, ?_, ⟨_, h0C, ?_⟩, ⟨_, hpC, ?_⟩, hCc.image _ hRc.continuousOn⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact sofa_reflect H h1 h1' h2 (eq_vec2 q ▸ hC hq)
    · simp only [R]; congr 1; simp; ring
    · simp only [R]; congr 1; simp

theorem slice_volume_sofa (y : ℝ) :
    MeasureTheory.volume {x : ℝ | !₂[x, y] ∈ sofa θ t₁} =
      (Icc 0 1).indicator (fun y => ENNReal.ofReal (len θ t₁ y)) y := by
  by_cases hy : y ∈ Icc 0 1
  · rw [indicator_of_mem hy]
    have hL := H.Lc_le_cx0 h1 h1' h2 hW hy
    have hx := H.cx0_le_x0 h1 h1' h2
    by_cases hH : y < Hn θ t₁
    · have hyH : y ∈ Icc 0 (Hn θ t₁) := ⟨hy.1, hH.le⟩
      have hLn := H.cx0_le_Ln h1 h1' h2 hW hyH
      have hLx := H.Ln_le_x0 h1 h1' h2 hyH
      have e : {x : ℝ | !₂[x, y] ∈ sofa θ t₁} =
          Icc (Lc θ t₁ y) (2 * x0 θ t₁ - Lc θ t₁ y) \
            Ioo (Ln θ t₁ y) (2 * x0 θ t₁ - Ln θ t₁ y) := by
        ext x
        simp only [mem_ofPred_eq, mem_sofa_iff H h1 h1' h2, Set.mem_sdiff, mem_Icc, mem_Ioo]
        have := hy.1; have := hy.2
        tauto
      rw [e, volume_Icc_diff_Ioo (by linarith) (by linarith) (by linarith), len,
        indicator_of_mem (show y ∈ Ico 0 (Hn θ t₁) from ⟨hy.1, hH⟩)]
      congr 1; ring
    · have e : {x : ℝ | !₂[x, y] ∈ sofa θ t₁} = Icc (Lc θ t₁ y) (2 * x0 θ t₁ - Lc θ t₁ y) := by
        ext x
        simp only [mem_ofPred_eq, mem_sofa_iff H h1 h1' h2, mem_Icc]
        have := hy.1; have := hy.2
        tauto
      rw [e, Real.volume_Icc, len,
        indicator_of_notMem (show y ∉ Ico 0 (Hn θ t₁) from fun h => hH h.2)]
      congr 1; ring
  · rw [indicator_of_notMem hy]
    have : {x : ℝ | !₂[x, y] ∈ sofa θ t₁} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_sofa_iff H h1 h1' h2, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, h1⟩, -⟩
      exact hy ⟨h0, h1⟩
    rw [this, MeasureTheory.measure_empty]

open MeasureTheory in
/-- **The area (13.4) of `S`**, by horizontal slices. -/
theorem volume_sofa :
    volume (sofa θ t₁) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * (1 + cos u)) := by
  have hHn := H.Hn_le_one h1 h1' h2
  have hq0 := (H.qy_psi_pos h1).le
  have hqH := H.qy_psi_le_Hn h1 h1' h2
  obtain ⟨hLi, hLv⟩ := H.integral_Lc h1 h1' h2
  obtain ⟨hTi, hTv⟩ := H.integral_tail h1 h1' h2
  obtain ⟨hCi, hCv⟩ := H.integral_core h1 h1' h2
  set g := fun y => x0 θ t₁ - Ln θ t₁ y with hg
  have hgT : EqOn (fun y => x0 θ t₁ - ex θ t₁ (Function.invFunOn (ey θ t₁) (Icc 0 (θ - t₁)) y)) g
      (Icc 0 (qy θ t₁ (θ - t₁))) := fun y hy => by simp only [hg, Ln, if_pos hy.2]
  have hgC : EqOn (fun y => x0 θ t₁ - qx θ t₁ (Function.invFunOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)) y))
      g (Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) := fun y hy => by
    simp only [hg, Ln, if_neg (not_le.2 hy.1)]
  have hgTi : IntegrableOn g (Icc 0 (qy θ t₁ (θ - t₁))) := hTi.congr_fun hgT measurableSet_Icc
  have hgCi : IntegrableOn g (Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) :=
    (hCi.mono_set Ioc_subset_Icc_self).congr_fun hgC measurableSet_Ioc
  have hdisj : Disjoint (Icc 0 (qy θ t₁ (θ - t₁))) (Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1.2 h2.1
  have hunion := Icc_union_Ioc_eq_Icc hq0 hqH
  have hgi : IntegrableOn g (Icc 0 (Hn θ t₁)) := by rw [← hunion]; exact hgTi.union hgCi
  have hgv : ∫ y in Icc 0 (Hn θ t₁), g y =
      (∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * sin u * (x0 θ t₁ - ex θ t₁ u)) +
      ∫ u in (θ / 2)..(θ - t₁),
        -(GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u) * (x0 θ t₁ - qx θ t₁ u) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hgTi hgCi,
      setIntegral_congr_fun measurableSet_Icc hgT.symm,
      setIntegral_congr_fun measurableSet_Ioc hgC.symm, ← integral_Icc_eq_integral_Ioc]
    rw [hTv, hCv]
  have hind : IntegrableOn ((Ico 0 (Hn θ t₁)).indicator g) (Icc 0 1) :=
    ((integrable_indicator_iff measurableSet_Ico).2
      (hgi.mono_set Ico_subset_Icc_self)).integrableOn
  have hlen : IntegrableOn (len θ t₁) (Icc 0 1) := (hLi.const_mul 2).sub (hind.const_mul 2)
  have hnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ len θ t₁ y := fun y hy => by
    have hL := H.Lc_le_cx0 h1 h1' h2 hW hy
    have hx := H.cx0_le_x0 h1 h1' h2 hW
    rw [len]
    by_cases hH : y < Hn θ t₁
    · rw [indicator_of_mem (show y ∈ Ico 0 (Hn θ t₁) from ⟨hy.1, hH⟩)]
      have := H.cx0_le_Ln h1 h1' h2 hW ⟨hy.1, hH.le⟩
      linarith
    · rw [indicator_of_notMem (show y ∉ Ico 0 (Hn θ t₁) from fun h => hH h.2)]
      linarith
  have hmeas : MeasurableSet (sofa θ t₁) := (isClosed_sofa H h1 h1' h2).measurableSet
  rw [OnePhase.volume_eq_lintegral_horiz hmeas]
  simp_rw [slice_volume_sofa H h1 h1' h2 hW]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hlen
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn))]
  congr 1
  rw [← H.slice_identity]
  have e1 : ∫ y in Icc (0 : ℝ) 1, len θ t₁ y =
      2 * (∫ y in Icc (0 : ℝ) 1, (x0 θ t₁ - Lc θ t₁ y)) -
        2 * ∫ y in Icc (0 : ℝ) 1, (Ico 0 (Hn θ t₁)).indicator g y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hLi.const_mul 2) (hind.const_mul 2)]
    rfl
  rw [e1, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hHn)),
    ← integral_Icc_eq_integral_Ico, hgv, hLv]
  ring


end Hyp

/-- A closed connected subset of the sofa cut out along a continuous rotation path is a moving
sofa, with the same motion (the motion of `isMovingSofa_sofaOfRotateTranslatePath`). -/
theorem isMovingSofa_of_subset {θ : ℝ} (hθ : 0 ≤ θ) {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc 0 θ)) (hp₀ : p 0 = 0) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ sofaOfRotateTranslatePath θ p) (hconn : IsConnected S) (hcl : IsClosed S) :
    IsMovingSofa θ S fun t => (rotateTranslate ↑((t : ℝ) * θ : ℝ) (p ((t : ℝ) * θ))).symm := by
  have hmem : ∀ t : unitInterval, (t : ℝ) * θ ∈ Set.Icc 0 θ := fun t =>
    ⟨mul_nonneg t.2.1 hθ, mul_le_of_le_one_left hθ t.2.2⟩
  refine ⟨hconn, hcl, ?_, ?_, hS.trans (sofaOfRotateTranslatePath_subset_firstArm hp₀), ?_, ?_⟩
  · refine continuous_E2 fun x => ?_
    simp only [rotateTranslate_symm_apply, ← Real.Angle.coe_neg, Orientation.rotation_apply,
      Real.Angle.cos_coe, Real.Angle.sin_coe]
    refine Continuous.sub (by fun_prop) ?_
    exact hp.comp_continuous (by fun_prop) hmem
  · simp only [Set.Icc.coe_zero, zero_mul, Real.Angle.coe_zero, hp₀, rotateTranslate_zero_zero]
    rfl
  · rintro t _ ⟨x, hx, rfl⟩
    have h := Set.mem_iInter₂.mp (hS hx).2 (t * θ) (hmem t)
    obtain ⟨y, hy, rfl⟩ := h
    simpa using hy
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hS hx).1.2
    simpa using hy

namespace Hyp

variable {θ t₁ : ℝ} (H : ThreeSofa.Hyp θ t₁) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
  (h2 : T2 θ t₁) (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2)
include H h1 h1' h2 hW

/-- **`S` is a pattern-I moving sofa** (Definition 13.2.1, Proposition 13.3.5): it is nonempty,
compact and connected, lies in the strip `P`, and lies in the hallway `L_t(y(t))` for every
`t ∈ [0, θ]`, where `y = outerCorner θ f` is continuous with `y₂(0) = y₂(θ) = 1`.  It is also a
moving sofa in the sense of the specification, with the motion along `pathOfArm θ f`. -/
theorem patternI :
    (sofa θ t₁).Nonempty ∧ IsCompact (sofa θ t₁) ∧ IsConnected (sofa θ t₁) ∧
      sofa θ t₁ ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ (threePhaseArm θ t₁)) (Icc 0 θ) ∧
      outerCorner θ (threePhaseArm θ t₁) 0 1 = 1 ∧ outerCorner θ (threePhaseArm θ t₁) θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, sofa θ t₁ ⊆ Acute.hallAt θ t (outerCorner θ (threePhaseArm θ t₁) t)) ∧
      IsMovingSofa θ (sofa θ t₁) fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ)
          (pathOfArm θ (threePhaseArm θ t₁) ((t : ℝ) * θ))).symm := by
  have hc := isConnected_sofa H h1 h1' h2 hW
  have hsub := sofa_subset H h1 h1' h2 hW
  have hoc : outerCorner θ (threePhaseArm θ t₁) =
      fun t => !₂[Y0 θ (threePhaseArm θ t₁) t, Y1 θ (threePhaseArm θ t₁) t] := by
    funext t; exact eq_vec2 _
  refine ⟨hc.nonempty, isCompact_sofa H h1 h1' h2, hc, fun p hp => ?_, ?_, Y1_zero _ _,
    Y1_self H.continuous_arm, fun t ht p hp => ?_, isMovingSofa_of_subset H.θ_pos.le
      (continuous_pathOfArm θ H.continuous_arm).continuousOn (pathOfArm_zero θ _) hsub hc
      (isClosed_sofa H h1 h1' h2)⟩
  · exact ⟨hp.1.1, hp.1.2.1⟩
  · rw [hoc]
    exact (continuous_vec2 (continuous_Y0 θ H.continuous_arm)
      (continuous_Y1 θ H.continuous_arm)).continuousOn
  · have h := hsub hp
    rw [threePhaseSofa, Acute.sofaOfArm_eq_hallAt H.sin_ne] at h
    exact mem_iInter₂.1 h.2 t ht

end Hyp

end AngledSofa.ThreeSofa.Valid3
