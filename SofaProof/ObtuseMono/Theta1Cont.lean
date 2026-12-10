import SofaProof.ObtuseMono.FrontierNull
import SofaProof.ObtuseMono.FiveAnti
import SofaProof.AcuteMono.AreaCont

/-!
# Continuity of the five-phase area at `θ₁`

The proof of Theorem 13.6.5(a) (Section 16.5.2) says: "The area is continuous at θ₁ and θ₂ by
the matching of the phase data."  At `θ₁` the Gerver-type branch (`ψ < θ / 2`) meets the
obtuse-type branch (`ψ ≥ θ / 2`), and `ψ(θ₁) = θ₁ / 2`.  We prove `ObtuseFiveAreaContinuousθ₁`
by dominated convergence (`ArmFamily.tendsto_volume`, `VolCont.lean`):

* the branch constants are continuous at `θ₁` (`IsGerverBranch`), so every piece of the arm
  (`fI`, `fMid`, `fIV`, `gII`, `gI`) is jointly continuous in `(θ, t)` at `(θ₁, u)`;
* at `θ₁` the phase-IV piece of the Gerver type and the phase-IV piece of the obtuse type agree:
  with `ψ = θ / 2` the junction equation gives `fMid(θ/2) = gII(θ/2)`, and `fIV` and
  `gII(θ - ·)` solve the same linear equation `y' = cot θ · y + r` (`fIV_eq_gII`, uniqueness of
  linear ODE solutions).  Hence the arm is jointly continuous at `(θ₁, u)` for every `u` off the
  three breakpoints `φ(θ₁)`, `θ₁ / 2`, `θ₁ - φ(θ₁)`;
* the arms are bounded uniformly near `θ₁`: off the core they are `fI` and `gI(θ - ·)`, and on the
  core they lie between their end values, because `F` increases there (the validity condition
  (P1), `FiveSofa.FiveValidity`).

The frontier of `G_{θ₁}` is null by `volume_frontier_sofaOfArm` (`FrontierNull.lean`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-! ## Joint continuity of `gII` -/

section GII

set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] {θ : X → ℝ} (hθ : Continuous θ)
  (hs : ∀ p, sin (θ p) ≠ 0) (hc2 : ∀ p, cos (θ p / 2) ≠ 0)
include hθ hs hc2

theorem continuous_gII' {φ lam t : X → ℝ} (hφ : Continuous φ) (hl : Continuous lam)
    (ht : Continuous t) : Continuous fun p => gII (θ p) (φ p) (lam p) (t p) := by
  unfold gII
  have htan := AcuteMono.continuous_tan_half' hθ hs hc2
  have hcot : Continuous fun p => -(cos (θ p) / sin (θ p)) :=
    (Continuous.div (by fun_prop) (by fun_prop) hs).neg
  refine AcuteMono.continuous_linODE_param' hcot ?_ hφ
    (AcuteMono.continuous_gI' hθ hs hc2 hl hφ) ht
  have hM : Continuous fun q : X × ℝ => fMid (θ q.1) (φ q.1) (lam q.1) q.2 :=
    AcuteMono.continuous_fMid' (hθ.comp continuous_fst) (fun q => hs q.1) (fun q => hc2 q.1)
      (hφ.comp continuous_fst) (hl.comp continuous_fst) continuous_snd
  change Continuous fun q : X × ℝ =>
    1 / 2 - tan (θ q.1 / 2) / (2 * sin (θ q.1)) -
      fMid (θ q.1) (φ q.1) (lam q.1) q.2 / (2 * sin (θ q.1))
  exact Continuous.sub (Continuous.sub continuous_const (Continuous.div
    (htan.comp continuous_fst) (by fun_prop) fun q => mul_ne_zero two_ne_zero (hs q.1)))
    (Continuous.div hM (by fun_prop) fun q => mul_ne_zero two_ne_zero (hs q.1))

end GII

theorem continuousOn_gII_O :
    ContinuousOn (fun p : AcuteMono.Par × ℝ => gII p.1.1 p.1.2.1 p.1.2.2.2 (p.1.1 - p.2))
      AcuteMono.Opn := by
  have h1 : Continuous (fun p : AcuteMono.Opn => (p : AcuteMono.Par × ℝ).1.1) := by fun_prop
  have h2 : Continuous (fun p : AcuteMono.Opn => (p : AcuteMono.Par × ℝ).1.2.1) := by fun_prop
  have h4 : Continuous (fun p : AcuteMono.Opn => (p : AcuteMono.Par × ℝ).1.2.2.2) := by fun_prop
  have h5 : Continuous (fun p : AcuteMono.Opn => (p : AcuteMono.Par × ℝ).2) := by fun_prop
  exact AcuteMono.continuousOn_Opn
    (continuous_gII' h1 AcuteMono.Opn_sin AcuteMono.Opn_cos h2 h4 (h1.sub h5))

/-! ## Uniqueness for the linear equation, and the agreement at `ψ = θ / 2` -/

/-- Two solutions of `y' = k y + r` on `ℝ` that agree at one point agree everywhere. -/
theorem eq_of_linear_deriv {k : ℝ} {r f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (k * f t + r t) t)
    (hg : ∀ t, HasDerivAt g (k * g t + r t) t) {t₀ : ℝ} (h0 : f t₀ = g t₀) (t : ℝ) :
    f t = g t := by
  have hw : ∀ t, HasDerivAt (fun y => exp (-(k * y)) * (f y - g y)) 0 t := by
    intro t
    have he : HasDerivAt (fun y => exp (-(k * y))) (exp (-(k * t)) * -(k * 1)) t :=
      ((hasDerivAt_id' t).const_mul k).neg.exp
    exact (he.mul ((hf t).sub (hg t))).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
    (fun t => (hw t).deriv) t t₀
  simp only [h0, sub_self, mul_zero] at hc
  rcases mul_eq_zero.mp hc with h | h
  · exact absurd h (exp_pos _).ne'
  · linarith

/-- **At `ψ = θ / 2` the phase-IV arm of the Gerver type is the phase-IV arm of the obtuse
type**: `fIV` and `gII(θ - ·)` solve the same linear equation, and they agree at `θ / 2` when
`fMid(θ/2) = gII(θ/2)`. -/
theorem fIV_eq_gII {θ φ lam : ℝ} (h : fMid θ φ lam (θ / 2) = gII θ φ lam (θ / 2)) (u : ℝ) :
    fIV θ φ (θ / 2) lam u = gII θ φ lam (θ - u) := by
  have hM := continuous_fMid θ φ lam
  have hr : Continuous fun x => (fMid θ φ lam (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2 := by
    fun_prop
  have hr2 : Continuous fun x => 1 / 2 - tan (θ / 2) / (2 * sin θ) - fMid θ φ lam x / (2 * sin θ) :=
    by fun_prop
  refine eq_of_linear_deriv (k := cos θ / sin θ)
    (r := fun x => (fMid θ φ lam (θ - x) + tan (θ / 2)) / (2 * sin θ) - 1 / 2)
    (f := fIV θ φ (θ / 2) lam) (g := fun u => gII θ φ lam (θ - u))
    (fun t => by unfold fIV; exact hasDerivAt_linODE _ hr _ _ t) (fun t => ?_)
    (t₀ := θ - θ / 2) ?_ u
  · have h1 := (hasDerivAt_linODE (-(cos θ / sin θ)) hr2 φ (gI θ lam φ) (θ - t)).comp t
      ((hasDerivAt_id' t).const_sub θ)
    refine h1.congr_deriv ?_
    simp only [gII]
    ring
  · show linODE _ _ (θ - θ / 2) (fMid θ φ lam (θ - θ / 2)) (θ - θ / 2) = gII θ φ lam (θ - (θ - θ / 2))
    rw [linODE_self, show θ - (θ - θ / 2) = θ / 2 by ring, show θ - θ / 2 = θ / 2 by ring]
    exact h

/-! ## Piecewise continuity -/

/-- A function that near `z₀` agrees, pointwise, with one of two functions continuous at `z₀`
with the same value there is continuous at `z₀`. -/
theorem continuousAt_of_ev_or {X : Type*} [TopologicalSpace X] {f G H : X → ℝ} {z₀ : X}
    (hG : ContinuousAt G z₀) (hH : ContinuousAt H z₀) (hGH : G z₀ = H z₀)
    (hev : ∀ᶠ z in 𝓝 z₀, f z = G z ∨ f z = H z) : ContinuousAt f z₀ := by
  have hf0 : f z₀ = G z₀ := by
    rcases hev.self_of_nhds with h | h
    · exact h
    · rw [h, hGH]
  rw [ContinuousAt, hf0, tendsto_nhds]
  intro U hU hmem
  have h1 := hG.preimage_mem_nhds (hU.mem_nhds hmem)
  have h2 := hH.preimage_mem_nhds (hU.mem_nhds (hGH ▸ hmem))
  filter_upwards [hev, h1, h2] with z h ha hb
  rcases h with h | h
  · show f z ∈ U
    rw [h]; exact ha
  · show f z ∈ U
    rw [h]; exact hb

/-! ## Bounds on the arm -/

theorem abs_fI_le {θ lam t : ℝ} (hs : 0 < sin θ) : |fI θ lam t| ≤ 1 / 2 + 1 / sin θ + |lam| := by
  have h2s : (0 : ℝ) < 2 * sin θ := by linarith
  have h1 : |(1 + cos t) / (2 * sin θ)| ≤ 1 / sin θ := by
    rw [abs_div, abs_of_pos h2s, div_le_div_iff₀ h2s hs]
    have : |1 + cos t| ≤ 2 :=
      abs_le.mpr ⟨by linarith [neg_one_le_cos t], by linarith [cos_le_one t]⟩
    nlinarith
  have h2 : |lam * sin t| ≤ |lam| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  unfold fI
  calc _ ≤ |(1 + cos t) / (2 * sin θ)| + |lam * sin t| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem abs_gI_le {θ lam t : ℝ} (hs : 0 < sin θ) : |gI θ lam t| ≤ 1 / 2 + 1 / sin θ + |lam| := by
  have h2s : (0 : ℝ) < 2 * sin θ := by linarith
  have h0 : |-sin t / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_two]; linarith [abs_sin_le_one t]
  have h1 : |cos θ * (1 + cos t) / (2 * sin θ)| ≤ 1 / sin θ := by
    rw [abs_div, abs_of_pos h2s, div_le_div_iff₀ h2s hs, abs_mul]
    have : |1 + cos t| ≤ 2 :=
      abs_le.mpr ⟨by linarith [neg_one_le_cos t], by linarith [cos_le_one t]⟩
    have hc := abs_cos_le_one θ
    have := mul_le_mul hc this (abs_nonneg _) zero_le_one
    nlinarith
  have h2 : |lam * sin (θ - t)| ≤ |lam| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  unfold gI
  calc _ ≤ |-sin t / 2 - cos θ * (1 + cos t) / (2 * sin θ)| + |lam * sin (θ - t)| :=
        abs_add_le _ _
    _ ≤ |-sin t / 2| + |cos θ * (1 + cos t) / (2 * sin θ)| + |lam * sin (θ - t)| := by
        linarith [abs_sub (-sin t / 2) (cos θ * (1 + cos t) / (2 * sin θ))]
    _ ≤ _ := by linarith

theorem arm_of_le {θ φ ψ lam x : ℝ} (h : x ≤ φ) :
    obtuseFivePhaseArm θ φ ψ lam x = fI θ lam x := by
  simp only [obtuseFivePhaseArm, fivePhaseArm, obtuseTypeArm, if_pos h, ite_self]

theorem arm_of_gt {θ φ ψ lam x : ℝ} (hc : obtuseTriple θ (φ, ψ, lam)) (h : θ - φ < x) :
    obtuseFivePhaseArm θ φ ψ lam x = gI θ lam (θ - x) := by
  rcases hc with ⟨hφ, hφψ, hψ, -⟩ | ⟨hφ, h1, h2, -⟩
  · simp only [obtuseFivePhaseArm, if_pos (show ψ < θ / 2 from hψ), fivePhaseArm,
      if_neg (not_le.mpr (show φ < x by linarith)), if_neg (not_le.mpr (show θ - ψ < x by linarith)),
      if_neg (not_le.mpr h)]
  · simp only [obtuseFivePhaseArm, if_neg (not_lt.mpr (show θ / 2 ≤ ψ from h1)), obtuseTypeArm,
      if_neg (not_le.mpr (show φ < x by linarith)), if_neg (not_le.mpr (show θ - ψ < x by linarith)),
      if_neg (not_le.mpr (show ψ < x by linarith)), if_neg (not_le.mpr h)]

/-- A uniform bound on the five-phase arm at a root where `F` increases on the core. -/
theorem abs_arm_le {θ φ ψ lam : ℝ} (hs : 0 < sin θ) (hc : obtuseTriple θ (φ, ψ, lam))
    (hP1 : StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - φ))) (x : ℝ) :
    |obtuseFivePhaseArm θ φ ψ lam x| ≤ 1 / 2 + 1 / sin θ + |lam| := by
  have hI := phaseI_of_root hc
  have hφ0 : 0 < φ := by rcases hc with h | h; exacts [h.1, h.1]
  have hφθ : φ ≤ θ - φ := by
    rcases hc with ⟨_, h1, h2, -⟩ | ⟨_, h1, h2, -⟩ <;> linarith
  rcases le_or_gt x φ with hx | hx
  · rw [arm_of_le hx]; exact abs_fI_le hs
  rcases le_or_gt x (θ - φ) with hx' | hx'
  · have hmono := hP1.monotoneOn
    have e1 : obtuseFivePhaseArm θ φ ψ lam φ = fI θ lam φ := hI.1 φ ⟨hφ0.le, le_rfl⟩
    have e2 : obtuseFivePhaseArm θ φ ψ lam (θ - φ) = gI θ lam φ := hI.2 φ ⟨hφ0.le, le_rfl⟩
    have m1 := hmono ⟨le_rfl, hφθ⟩ ⟨hx.le, hx'⟩ hx.le
    have m2 := hmono ⟨hx.le, hx'⟩ ⟨hφθ, le_rfl⟩ hx'
    unfold Fa at m1 m2
    rw [div_le_div_iff_of_pos_right hs] at m1 m2
    rw [e1] at m1
    rw [e2] at m2
    have b1 := abs_fI_le (lam := lam) (t := φ) hs
    have b2 := abs_gI_le (lam := lam) (t := φ) hs
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b2.2]
  · rw [arm_of_gt hc hx']; exact abs_gI_le hs

/-! ## The branch at `θ₁` -/

section Theta1

variable (po : ObtuseParameters)
include po

theorem θ₁_pos : 0 < θ₁ := lt_trans (by positivity) po.order.1

theorem θ₁_lt_pi : θ₁ < π := po.order.2.1.trans (θ₂_lt_pi po)

theorem ev_mem_θ₁ : ∀ᶠ θ in 𝓝 θ₁, θ ∈ Ioo (π / 2) θ₂ := Ioo_mem_nhds po.order.1 po.order.2.1

theorem continuousAt_cc : ContinuousAt obtuseFivePhaseConstants θ₁ :=
  po.branch.1.continuousAt (Ico_mem_nhds po.order.1 po.order.2.1)

theorem ψ_θ₁ : (obtuseFivePhaseConstants θ₁).2.1 = θ₁ / 2 := (theta1Spec_θ₁ po).2.2

theorem root_θ₁ : ObtuseTypeRoot θ₁ (obtuseFivePhaseConstants θ₁).1
    (obtuseFivePhaseConstants θ₁).2.1 (obtuseFivePhaseConstants θ₁).2.2 := by
  rcases obtuseTriple_branch po ⟨po.order.1, po.order.2.1⟩ with h | h
  · exact absurd h.2.2.1 (by rw [ψ_θ₁ po]; exact lt_irrefl _)
  · exact h

/-- At `θ₁`, with `ψ = θ₁ / 2`, the junction equation reads `fMid(θ₁/2) = gII(θ₁/2)`. -/
theorem fMid_eq_gII_θ₁ :
    fMid θ₁ (obtuseFivePhaseConstants θ₁).1 (obtuseFivePhaseConstants θ₁).2.2 (θ₁ / 2) =
      gII θ₁ (obtuseFivePhaseConstants θ₁).1 (obtuseFivePhaseConstants θ₁).2.2 (θ₁ / 2) := by
  have hm0 : obtuseTypeMatch θ₁ (obtuseFivePhaseConstants θ₁).1
      (obtuseFivePhaseConstants θ₁).2.1 (obtuseFivePhaseConstants θ₁).2.2 := (root_θ₁ po).2.2.2
  have hm := hm0.1
  rw [ψ_θ₁ po, sub_self, show θ₁ - θ₁ / 2 = θ₁ / 2 by ring] at hm
  have hC0 : C₀ θ₁ 0 = 1 := by unfold C₀; split_ifs <;> simp
  have hS1 : S₁ θ₁ 0 = 0 := by simp [S₁]
  rw [hC0, hS1, zero_mul, add_zero, mul_one] at hm
  have hs : sin θ₁ ≠ 0 := (sin_pos_of_pos_of_lt_pi (θ₁_pos po) (θ₁_lt_pi po)).ne'
  have := (mul_eq_zero.mp hm).resolve_right hs
  linarith

/-- The parameter point `((θ, c(θ)), t)` of `AcuteMono.Par × ℝ`, continuous at `(θ₁, u)`. -/
theorem continuousAt_piece {G : AcuteMono.Par × ℝ → ℝ} (hG : ContinuousOn G AcuteMono.Opn)
    (u : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => G ((z.1, obtuseFivePhaseConstants z.1), z.2)) (θ₁, u) := by
  have hQ : ContinuousAt (fun z : ℝ × ℝ =>
      (((z.1, obtuseFivePhaseConstants z.1), z.2) : AcuteMono.Par × ℝ)) (θ₁, u) :=
    (continuousAt_fst.prodMk ((continuousAt_cc po).comp (f := Prod.fst) (x := (θ₁, u)) continuousAt_fst)).prodMk
      continuousAt_snd
  have hmem : (((θ₁, obtuseFivePhaseConstants θ₁), u) : AcuteMono.Par × ℝ) ∈ AcuteMono.Opn :=
    ⟨θ₁_pos po, θ₁_lt_pi po⟩
  exact ContinuousAt.comp (g := G) (hG.continuousAt (AcuteMono.isOpen_Opn.mem_nhds hmem)) hQ

/-- **The arm is jointly continuous at `(θ₁, u)` for almost every `u`.** -/
theorem ae_continuousAt_armO :
    ∀ᵐ u, ContinuousAt (fun z : ℝ × ℝ => armO z.1 z.2) (θ₁, u) := by
  have hR := root_θ₁ po
  have hψ := ψ_θ₁ po
  have hφh : (obtuseFivePhaseConstants θ₁).1 < θ₁ / 2 := by linarith [hR.2.2.1]
  have hnull : volume ({(obtuseFivePhaseConstants θ₁).1, θ₁ / 2,
      θ₁ - (obtuseFivePhaseConstants θ₁).1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  obtain ⟨n1, n2, n3⟩ := hu
  have hc : ContinuousAt (fun z : ℝ × ℝ => obtuseFivePhaseConstants z.1) (θ₁, u) :=
    (continuousAt_cc po).comp (f := Prod.fst) (x := (θ₁, u)) continuousAt_fst
  have hφz : ContinuousAt (fun z : ℝ × ℝ => (obtuseFivePhaseConstants z.1).1) (θ₁, u) := hc.fst
  have hψz : ContinuousAt (fun z : ℝ × ℝ => (obtuseFivePhaseConstants z.1).2.1) (θ₁, u) :=
    hc.snd.fst
  have hx : ContinuousAt (fun z : ℝ × ℝ => z.2) (θ₁, u) := continuousAt_snd
  have hθφ : ContinuousAt (fun z : ℝ × ℝ => z.1 - (obtuseFivePhaseConstants z.1).1) (θ₁, u) :=
    continuousAt_fst.sub hφz
  have hθψ : ContinuousAt (fun z : ℝ × ℝ => z.1 - (obtuseFivePhaseConstants z.1).2.1) (θ₁, u) :=
    continuousAt_fst.sub hψz
  have cfI := continuousAt_piece po AcuteMono.continuousOn_fI_O u
  have cfMid := continuousAt_piece po AcuteMono.continuousOn_fMid_O u
  have cfIV := continuousAt_piece po AcuteMono.continuousOn_fIV_O u
  have cgII := continuousAt_piece po continuousOn_gII_O u
  have cgI := continuousAt_piece po AcuteMono.continuousOn_gI_O u
  rcases lt_or_gt_of_ne n1 with r1 | r1
  · -- phase I
    refine continuousAt_of_ev_or
      (G := fun z : ℝ × ℝ => fI z.1 (obtuseFivePhaseConstants z.1).2.2 z.2) cfI cfI rfl ?_
    filter_upwards [hx.eventually_lt hφz r1] with z a
    left
    exact arm_of_le a.le
  rcases lt_or_gt_of_ne n2 with r2 | r2
  · -- phase II
    refine continuousAt_of_ev_or (G := fun z : ℝ × ℝ =>
      fMid z.1 (obtuseFivePhaseConstants z.1).1 (obtuseFivePhaseConstants z.1).2.2 z.2)
      cfMid cfMid rfl ?_
    have e2 := hx.eventually_lt hθψ (show u < θ₁ - (obtuseFivePhaseConstants θ₁).2.1 by
      rw [hψ]; linarith)
    filter_upwards [hφz.eventually_lt hx r1, e2] with z a b
    left
    by_cases hg : (obtuseFivePhaseConstants z.1).2.1 < z.1 / 2
    · simp only [armO, obtuseFivePhaseArm, if_pos hg, fivePhaseArm, if_neg (not_le.mpr a),
        if_pos b.le]
    · simp only [armO, obtuseFivePhaseArm, if_neg hg, obtuseTypeArm, if_neg (not_le.mpr a),
        if_pos b.le]
  have e1 := hθψ.eventually_lt hx (show θ₁ - (obtuseFivePhaseConstants θ₁).2.1 < u by
    rw [hψ]; linarith)
  have e2 := hψz.eventually_lt hx (show (obtuseFivePhaseConstants θ₁).2.1 < u by
    rw [hψ]; linarith)
  have e3 := hφz.eventually_lt hx (show (obtuseFivePhaseConstants θ₁).1 < u by linarith)
  rcases lt_or_gt_of_ne n3 with r3 | r3
  · -- phase IV, of either type
    refine continuousAt_of_ev_or (G := fun z : ℝ × ℝ =>
      fIV z.1 (obtuseFivePhaseConstants z.1).1 (obtuseFivePhaseConstants z.1).2.1
        (obtuseFivePhaseConstants z.1).2.2 z.2)
      (H := fun z : ℝ × ℝ =>
        gII z.1 (obtuseFivePhaseConstants z.1).1 (obtuseFivePhaseConstants z.1).2.2 (z.1 - z.2))
      cfIV cgII ?_ ?_
    · show fIV θ₁ (obtuseFivePhaseConstants θ₁).1 (obtuseFivePhaseConstants θ₁).2.1
          (obtuseFivePhaseConstants θ₁).2.2 u =
        gII θ₁ (obtuseFivePhaseConstants θ₁).1 (obtuseFivePhaseConstants θ₁).2.2 (θ₁ - u)
      rw [hψ]
      exact fIV_eq_gII (fMid_eq_gII_θ₁ po) u
    filter_upwards [e1, e2, e3, hx.eventually_lt hθφ r3] with z b c a d
    by_cases hg : (obtuseFivePhaseConstants z.1).2.1 < z.1 / 2
    · left
      simp only [armO, obtuseFivePhaseArm, if_pos hg, fivePhaseArm, if_neg (not_le.mpr a),
        if_neg (not_le.mpr b), if_pos d.le]
    · right
      simp only [armO, obtuseFivePhaseArm, if_neg hg, obtuseTypeArm, if_neg (not_le.mpr a),
        if_neg (not_le.mpr b), if_neg (not_le.mpr c), if_pos d.le]
  · -- phase V
    refine continuousAt_of_ev_or
      (G := fun z : ℝ × ℝ => gI z.1 (obtuseFivePhaseConstants z.1).2.2 (z.1 - z.2))
      cgI cgI rfl ?_
    filter_upwards [e1, e2, e3, hθφ.eventually_lt hx r3] with z b c a d
    left
    by_cases hg : (obtuseFivePhaseConstants z.1).2.1 < z.1 / 2
    · simp only [armO, obtuseFivePhaseArm, if_pos hg, fivePhaseArm, if_neg (not_le.mpr a),
        if_neg (not_le.mpr b), if_neg (not_le.mpr d)]
    · simp only [armO, obtuseFivePhaseArm, if_neg hg, obtuseTypeArm, if_neg (not_le.mpr a),
        if_neg (not_le.mpr b), if_neg (not_le.mpr c), if_neg (not_le.mpr d)]

/-- **The arms are bounded uniformly near `θ₁`.** -/
theorem ev_bound_armO (hfv : FiveValidity) :
    ∃ C, ∀ᶠ θ in 𝓝 θ₁, ∀ x, |x| ≤ 10 → |armO θ x| ≤ C := by
  have hs1 : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi (θ₁_pos po) (θ₁_lt_pi po)
  set σ := sin θ₁ / 2 with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  have hsin : ∀ᶠ θ in 𝓝 θ₁, σ < sin θ :=
    continuous_sin.continuousAt.eventually (lt_mem_nhds (by rw [hσdef]; linarith))
  have hl : ∀ᶠ θ in 𝓝 θ₁,
      |(obtuseFivePhaseConstants θ).2.2| < |(obtuseFivePhaseConstants θ₁).2.2| + 1 :=
    ((continuousAt_cc po).snd.snd.abs).eventually (gt_mem_nhds (by linarith))
  refine ⟨1 / 2 + 1 / σ + (|(obtuseFivePhaseConstants θ₁).2.2| + 1), ?_⟩
  filter_upwards [ev_mem_θ₁ po, hsin, hl] with θ hθ hs hl' x _
  have hsp : 0 < sin θ := hσ.trans hs
  have hT := obtuseTriple_branch po hθ
  have := abs_arm_le hsp hT (hfv θ hθ _ hT).P1 x
  have h1 : 1 / sin θ ≤ 1 / σ := one_div_le_one_div_of_le hσ hs.le
  unfold armO
  linarith

/-- The branch arms near `θ₁` form an `ArmFamily`. -/
theorem armFamily_θ₁ (hfv : FiveValidity) : ArmFamily θ₁ id armO where
  hΘ := continuousAt_id
  h0 := θ₁_pos po
  hπ := θ₁_lt_pi po
  hF := (ev_mem_θ₁ po).mono fun _ h => (oSetup_branch po hfv h).hf
  hB := ev_bound_armO po hfv
  hC := ae_continuousAt_armO po

omit po in
theorem Gobtuse_eq_armO {θ : ℝ} (h : θ < θ₂) : Gobtuse θ = sofaOfArm θ (armO θ) := by
  simp only [Gobtuse, if_pos h, obtuseFivePhaseSofa, armO]

end Theta1

/-- **Continuity of the five-phase area at `θ₁`** (proof of Theorem 13.6.5(a),
Section 16.5.2), from the validity conditions (P0) and (P1). -/
theorem obtuseFiveAreaContinuousθ₁ (po : ObtuseParameters) (hfv : FiveValidity) :
    ObtuseFiveAreaContinuousθ₁ := by
  have A := armFamily_θ₁ po hfv
  have hN' : volume (frontier (sofaOfArm (id θ₁) (armO θ₁))) = 0 :=
    volume_frontier_sofaOfArm (θ₁_pos po) (θ₁_lt_pi po)
      (oSetup_branch po hfv ⟨po.order.1, po.order.2.1⟩).hf
  have h : Tendsto (fun θ => volume (sofaOfArm θ (armO θ))) (𝓝 θ₁)
      (𝓝 (volume (sofaOfArm θ₁ (armO θ₁)))) := A.tendsto_volume hN'
  rw [← Gobtuse_eq_armO po.order.2.1] at h
  have h2 : Tendsto (fun θ => volume (Gobtuse θ)) (𝓝 θ₁) (𝓝 (volume (Gobtuse θ₁))) := by
    refine h.congr' ?_
    filter_upwards [ev_mem_θ₁ po] with θ hθ
    rw [Gobtuse_eq_armO hθ.2]
  have hne := volume_Gobtuse_ne_top po ⟨po.order.1, po.order.2.1.le⟩
  exact (ENNReal.tendsto_toReal hne).comp h2

end AngledSofa.ObtuseMono
