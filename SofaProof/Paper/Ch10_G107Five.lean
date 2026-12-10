import SofaProof.Paper.Ch10_G107Path
import SofaProof.Paper.Ch10_G107S
import SofaProof.Paper.Ch10_P1052
import SofaProof.Paper.Ch10_P1052E
import SofaProof.Acute.FiveCapIsCap
import SofaProof.Acute.Uniq2Rigid

/-!
# Theorem 10.7.1(b): Guttesen's five-phase branch

For `0 < θ ≤ π/2` and cuts `0 < φ < ψ < θ/2`, let `f = fivePhaseArm θ φ ψ (lamOf θ φ ψ)` be the
arm of the five-phase cap with these cuts (Proposition 10.2.2; `lamOf` is the constant fixed by
the continuity (P) at `θ − φ`), and `fivePath θ φ ψ = innerCorner θ f` its corner path, in the
frame of the specification (`q(0) = 0`, `y(0) = (τ, 1)`).

* `g107_fivePath_isFiveBranch`, `g107_fivePath_C1`, `g107_fivePath_C2`: `fivePath θ φ ψ` is a
  five-phase branch with cuts `φ, ψ` satisfying (C1) and (C2);
* `g107_five_unique`: every five-phase branch with cuts `φ, ψ` satisfying (C1) and (C2) is
  `fivePath θ φ ψ` on `[0, θ]` (the proof of Theorem 10.7.1(b): its arms, extended to `[0, θ]` by
  the symmetry, are an admissible pair of the five-phase cap with cuts `φ, ψ`, so they are the
  arms of Proposition 10.2.2);
* `g107_fivePath_C3_iff`: for `fivePath θ φ ψ`, (C3) is the matching equation (10.3);
* `g107_five_solution`: hence, for `φ* < θ ≤ π/2`, a solution of (C1)–(C3) has
  `(φ, ψ, λ) = fivePhaseConstants θ`, the solution of Theorem 10.5.1;
* `g107_five_cap`: and then `q = q_K + (τ, 0)` on `[0, θ]` and `S(q) = (K ∖ N(K)) + (τ, 0)` for the
  five-phase cap `K` of Definition 10.2.3 (normalized by `y(0) = (0, 1)`), and `S(q) = G θ`.
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa Filter Topology AngledSofa.Acute AngledSofa.Paper FivePhase
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- The corner path of the five-phase arm with cuts `φ, ψ` (frame `q(0) = 0`). -/
def fivePath (θ φ ψ : ℝ) : ℝ → ℝ² := innerCorner θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ))

/-! ## A corner path solving Guttesen's equation -/

/-- If `f` solves the arm equations of the phase `P` on `(a, b)` (with `g(t) = f(θ − t)`), its
corner path solves (g:ode) with phase `P` on `(a, b)`. -/
theorem g107_phaseODE_innerCorner (hs : sin θ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) (P : GPhase)
    {a b : ℝ}
    (df : ∀ t ∈ Ioo a b, HasDerivAt f ((f (θ - t) + cos θ * f t) / sin θ -
      (ind P.dq * ((f (θ - t) - tan (θ / 2)) / sin θ) + ind P.dB) / (1 + ind P.dB)) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt (fun t => f (θ - t))
      ((ind P.dq * ((f t - tan (θ / 2)) / sin θ) + ind P.dD) / (1 + ind P.dD) -
        (f t + cos θ * f (θ - t)) / sin θ) t) :
    PhaseODE θ P (innerCorner θ f) a b := by
  have hg : Continuous fun t => f (θ - t) := hf.comp (continuous_const.sub continuous_id)
  have h1 := g107_contDiffOn_one_of_hasDerivAt isOpen_Ioo df (by fun_prop)
  have h2 := g107_contDiffOn_one_of_hasDerivAt isOpen_Ioo dg (by fun_prop)
  have hC := g107_contDiffOn_two_innerCorner hs hf isOpen_Ioo h1 h2
  have hd := g107_deriv_innerCorner hs hf
  exact g107_ode_of_arms hs P hC (g := fun t => f (θ - t))
    (fun t _ => by rw [hd, g107_inner_symVel_u_al hs]; ring)
    (fun t _ => by rw [hd, g107_inner_symVel_u_be hs]; ring) df dg

section cuts

variable {φ ψ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) (hφ : 0 < φ) (hφψ : φ < ψ) (hψ : ψ < θ / 2)
include h0 h1 hφ hφψ hψ

theorem g107_continuous_fiveArm : Continuous (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) :=
  FivePhase.continuous_fivePhaseArm hφψ.le (by linarith) ((junction_iff h0 h1 hφ hφψ hψ).2 rfl)

/-- The corner path of the five-phase arm is a five-phase branch with cuts `φ, ψ`. -/
theorem g107_fivePath_isFiveBranch : IsFiveBranch θ φ ψ (fivePath θ φ ψ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  obtain ⟨A, -⟩ := prop1022_existsUnique h0 h1 hφ hφψ hψ
  have hf := g107_continuous_fiveArm h0 h1 hφ hφψ hψ
  refine ⟨hφ, hφψ, hψ, innerCorner_zero θ _, (g107_contDiff_innerCorner hs hf).contDiffOn,
    ?_, ?_, ?_, fun t _ => g107_mirror_innerCorner hs hf t⟩
  · refine g107_phaseODE_innerCorner hs hf _ (fun t ht => (A.dI t ht).1.congr_deriv ?_)
      (fun t ht => (A.dI t ht).2.congr_deriv ?_)
    · simp only [GPhase.p100, ind_false]; ring
    · simp only [GPhase.p100, ind_true, ind_false]; ring
  · refine g107_phaseODE_innerCorner hs hf _ (fun t ht => (A.dII t ht).1.congr_deriv ?_)
      (fun t ht => (A.dII t ht).2.congr_deriv ?_)
    · simp only [GPhase.p101, ind_true, ind_false]; ring
    · simp only [GPhase.p101, ind_true]; ring
  · have hsub : ∀ t ∈ Ioo ψ (θ / 2), t ∈ Ioo ψ (θ - ψ) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    refine g107_phaseODE_innerCorner hs hf _ (fun t ht => (A.dIII t (hsub t ht)).1.congr_deriv ?_)
      (fun t ht => (A.dIII t (hsub t ht)).2.congr_deriv ?_)
    · simp only [GPhase.p001, ind_true, ind_false]; ring
    · simp only [GPhase.p001, ind_true, ind_false]; ring

/-- The corner path of the five-phase arm satisfies (C1). -/
theorem g107_fivePath_C1 : ShootC1 θ (fivePath θ φ ψ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc1 : 1 + cos θ ≠ 0 := by
    linarith [cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π / 2) ≤ θ), h1⟩]
  obtain ⟨A, -⟩ := prop1022_existsUnique h0 h1 hφ hφψ hψ
  exact (g107_shootC1_innerCorner h0 hs hc1 (g107_continuous_fiveArm h0 h1 hφ hφψ hψ)).2 A.f0

/-- The corner path of the five-phase arm satisfies (C2). -/
theorem g107_fivePath_C2 : ShootC2 θ (fivePath θ φ ψ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  exact g107_shootC2_innerCorner h0 hs (g107_continuous_fiveArm h0 h1 hφ hφψ hψ)

/-- For the corner path of the five-phase arm, (C3) is the matching equation (10.3). -/
theorem g107_fivePath_C3_iff :
    ShootC3 θ φ ψ (fivePath θ φ ψ) ↔
      innerCorner θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) φ =
        tailB θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) (θ - ψ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc1 : 1 + cos θ ≠ 0 := by
    linarith [cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π / 2) ≤ θ), h1⟩]
  exact g107_shootC3_innerCorner h0 hs hc1 (g107_continuous_fiveArm h0 h1 hφ hφψ hψ)
    ⟨by linarith, hψ.le⟩

end cuts

/-! ## Gluing a linear equation across a point -/

/-- A continuous solution of `u' = k u + r` on `(a, h)` and on `(h, b)` solves it on `(a, b)`. -/
theorem g107_glue_lin {k r a h b : ℝ} {u : ℝ → ℝ} (hah : a < h) (hhb : h < b)
    (cu : ContinuousOn u (Icc a b)) (d1 : ∀ t ∈ Ioo a h, HasDerivAt u (k * u t + r) t)
    (d2 : ∀ t ∈ Ioo h b, HasDerivAt u (k * u t + r) t) :
    ∀ t ∈ Ioo a b, HasDerivAt u (k * u t + r) t := by
  set L := linODE k (fun _ => r) h (u h)
  have dL : ∀ t, HasDerivAt L (k * L t + r) t := fun t =>
    hasDerivAt_linODE k continuous_const h (u h) t
  have hL : L h = u h := linODE_self k _ h (u h)
  have cL : ContinuousOn L (Icc a b) :=
    (continuous_iff_continuousAt.2 fun t => (dL t).continuousAt).continuousOn
  have e1 : ∀ t ∈ Icc a h, u t = L t :=
    g107_lin_unique (r := fun _ => r) (cu.mono (Icc_subset_Icc le_rfl hhb.le))
      (cL.mono (Icc_subset_Icc le_rfl hhb.le)) d1 (fun t _ => dL t) ⟨hah.le, le_rfl⟩ hL.symm
  have e2 : ∀ t ∈ Icc h b, u t = L t :=
    g107_lin_unique (r := fun _ => r) (cu.mono (Icc_subset_Icc hah.le le_rfl))
      (cL.mono (Icc_subset_Icc hah.le le_rfl)) d2 (fun t _ => dL t) ⟨le_rfl, hhb.le⟩ hL.symm
  intro t ht
  have ev : u =ᶠ[𝓝 t] L := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rcases le_total x h with e | e
    · exact e1 x ⟨hx.1.le, e⟩
    · exact e2 x ⟨e, hx.2.le⟩
  have := (dL t).congr_of_eventuallyEq ev
  rwa [← ev.eq_of_nhds] at this

/-! ## Uniqueness of the five-phase branch -/

/-- **Uniqueness of the five-phase branch** (proof of Theorem 10.7.1(b)): for
`0 < θ ≤ π/2`, every five-phase branch with cuts `φ, ψ` satisfying (C1) and (C2) is the corner
path `fivePath θ φ ψ` of the five-phase arm on `[0, θ]`.

The arms `f, g` of the half path on `[0, θ/2]`, extended to `[0, θ]` by `f(t) = g(θ − t)`,
`g(t) = f(θ − t)` for `t > θ/2`, are continuous (by (C2), `f(θ/2) = g(θ/2)`), satisfy
`f(0) = g(θ) = 1/s` (by (C1)), and solve the arm equations of the five-phase cap with cuts
`φ, ψ` in all five phases (Lemmas 10.7.2 and 10.7.3 in phases I–III, their mirror images in
phases IV–V, and the linear equation of phase III across `θ/2`); by Proposition 10.2.2 they are
the arms of `fivePhaseArm θ φ ψ (lamOf θ φ ψ)`. A path is determined by its arms and `q(0) = 0`
on `[0, θ/2]`, and by the mirror condition on `[θ/2, θ]`. -/
theorem g107_five_unique (h0 : 0 < θ) (h1 : θ ≤ π / 2) {φ ψ : ℝ} {q : ℝ → ℝ²}
    (hB : IsFiveBranch θ φ ψ q) (hC1 : ShootC1 θ q) (hC2 : ShootC2 θ q) :
    ∀ t ∈ Icc 0 θ, q t = fivePath θ φ ψ t := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc1 : 1 + cos θ ≠ 0 := by
    linarith [cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π / 2) ≤ θ), h1⟩]
  have hc2 : cos (θ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
  obtain ⟨hφ, hφψ, hψ, hq0, hq, hI, hII, hIII, hmir⟩ := hB
  set D := Icc (0 : ℝ) (θ / 2) with hDdef
  set F := armF θ D q with hFdef
  set G := armG θ D q with hGdef
  have hF0 : F 0 = 1 / sin θ := (g107_shootC1_iff hs hc1 hq0).1 hC1
  have hFG : F (θ / 2) = G (θ / 2) := (g107_shootC2_iff hc2).1 hC2
  have cF : ContinuousOn F D := g107_continuousOn_armF (by linarith) hq
  have cG : ContinuousOn G D := g107_continuousOn_armG (by linarith) hq
  -- The arm equations in the three phases of the half path.
  have dLI : ∀ t ∈ Ioo 0 φ, HasDerivAt F ((G t + cos θ * F t) / sin θ - 0) t ∧
      HasDerivAt G (1 / 2 - (F t + cos θ * G t) / sin θ) t := fun t ht => by
    have H := g107_phase_arms hs hI (D := D)
      (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩) ht
    exact ⟨H.1.congr_deriv (by simp [GPhase.p100, hFdef, hGdef]), H.2.congr_deriv (by simp [GPhase.p100, hFdef, hGdef]; ring)⟩
  have dLII : ∀ t ∈ Ioo φ ψ,
      HasDerivAt F ((G t + cos θ * F t) / sin θ - (G t - tan (θ / 2)) / sin θ) t ∧
      HasDerivAt G ((1 + (F t - tan (θ / 2)) / sin θ) / 2 - (F t + cos θ * G t) / sin θ) t :=
    fun t ht => by
    have H := g107_phase_arms hs hII (D := D)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) ht
    exact ⟨H.1.congr_deriv (by simp [GPhase.p101, bigG, hFdef, hGdef]),
      H.2.congr_deriv (by simp [GPhase.p101, bigF, hFdef, hGdef]; ring)⟩
  have dLIII : ∀ t ∈ Ioo ψ (θ / 2),
      HasDerivAt F ((G t + cos θ * F t) / sin θ - (G t - tan (θ / 2)) / sin θ) t ∧
      HasDerivAt G ((F t - tan (θ / 2)) / sin θ - (F t + cos θ * G t) / sin θ) t := fun t ht => by
    have H := g107_phase_arms hs hIII (D := D)
      (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩) ht
    exact ⟨H.1.congr_deriv (by simp [GPhase.p001, bigG, hFdef, hGdef]),
      H.2.congr_deriv (by simp [GPhase.p001, bigF, hFdef, hGdef])⟩
  -- The arms extended by the symmetry.
  set fA : ℝ → ℝ := fun t => if t ≤ θ / 2 then F t else G (θ - t) with hfA
  set gA : ℝ → ℝ := fun t => if t ≤ θ / 2 then G t else F (θ - t) with hgA
  have fA_le : ∀ t, t ≤ θ / 2 → fA t = F t := fun t ht => if_pos ht
  have gA_le : ∀ t, t ≤ θ / 2 → gA t = G t := fun t ht => if_pos ht
  have fA_gt : ∀ t, θ / 2 < t → fA t = G (θ - t) := fun t ht => if_neg (not_le.2 ht)
  have gA_gt : ∀ t, θ / 2 < t → gA t = F (θ - t) := fun t ht => if_neg (not_le.2 ht)
  have fA_evl : ∀ t, t < θ / 2 → fA =ᶠ[𝓝 t] F := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with x hx; exact if_pos (le_of_lt hx)
  have gA_evl : ∀ t, t < θ / 2 → gA =ᶠ[𝓝 t] G := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with x hx; exact if_pos (le_of_lt hx)
  have fA_evr : ∀ t, θ / 2 < t → fA =ᶠ[𝓝 t] fun x => G (θ - x) := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with x hx; exact if_neg (not_le.2 hx)
  have gA_evr : ∀ t, θ / 2 < t → gA =ᶠ[𝓝 t] fun x => F (θ - x) := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with x hx; exact if_neg (not_le.2 hx)
  have hmaps : MapsTo (fun x => θ - x) (Icc (θ / 2) θ) D :=
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsplit : Icc 0 θ = Icc 0 (θ / 2) ∪ Icc (θ / 2) θ :=
    (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
  have cfA : ContinuousOn fA (Icc 0 θ) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact cF.congr fun t ht => fA_le t ht.2
    · refine (cG.comp (by fun_prop) hmaps).congr fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [← e, fA_le _ le_rfl, hFG]; simp only [Function.comp, show θ - θ / 2 = θ / 2 by ring]
      · exact fA_gt t e
  have cgA : ContinuousOn gA (Icc 0 θ) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact cG.congr fun t ht => gA_le t ht.2
    · refine (cF.comp (by fun_prop) hmaps).congr fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [← e, gA_le _ le_rfl, ← hFG]; simp only [Function.comp, show θ - θ / 2 = θ / 2 by ring]
      · exact gA_gt t e
  -- Phase III across `θ/2`: the linear equations `f' = k f + τ/s`, `g' = −k g − τ/s`.
  have dIIIf : ∀ t ∈ Ioo ψ (θ - ψ),
      HasDerivAt fA (cos θ / sin θ * fA t + tan (θ / 2) / sin θ) t := by
    refine g107_glue_lin (h := θ / 2) (by linarith) (by linarith)
      (cfA.mono (Icc_subset_Icc (by linarith) (by linarith))) (fun t ht => ?_) (fun t ht => ?_)
    · rw [fA_le t ht.2.le]
      exact ((dLIII t ht).1.congr_of_eventuallyEq (fA_evl t ht.2)).congr_deriv
        (by field_simp; ring)
    · have H := ((dLIII (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.comp_const_sub θ
        t).congr_of_eventuallyEq (fA_evr t ht.1)
      rw [fA_gt t ht.1]
      exact H.congr_deriv (by field_simp; ring)
  have dIIIg : ∀ t ∈ Ioo ψ (θ - ψ),
      HasDerivAt gA (-(cos θ / sin θ) * gA t + -(tan (θ / 2) / sin θ)) t := by
    refine g107_glue_lin (h := θ / 2) (by linarith) (by linarith)
      (cgA.mono (Icc_subset_Icc (by linarith) (by linarith))) (fun t ht => ?_) (fun t ht => ?_)
    · rw [gA_le t ht.2.le]
      exact ((dLIII t ht).2.congr_of_eventuallyEq (gA_evl t ht.2)).congr_deriv
        (by field_simp; ring)
    · have H := ((dLIII (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1.comp_const_sub θ
        t).congr_of_eventuallyEq (gA_evr t ht.1)
      rw [gA_gt t ht.1]
      exact H.congr_deriv (by field_simp; ring)
  -- The extended arms are an admissible pair of the five-phase cap with cuts `φ, ψ`.
  have A : FiveArms θ φ ψ fA gA := by
    refine ⟨h0, h1, hφ, hφψ, hψ, cfA, cgA, ?_, ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [fA_le 0 (by linarith)]; exact hF0
    · rw [gA_gt θ (by linarith), sub_self]; exact hF0
    · have ht' : t < θ / 2 := by linarith [ht.2]
      rw [fA_le t ht'.le, gA_le t ht'.le]
      exact ⟨(dLI t ht).1.congr_of_eventuallyEq (fA_evl t ht'),
        (dLI t ht).2.congr_of_eventuallyEq (gA_evl t ht')⟩
    · have ht' : t < θ / 2 := by linarith [ht.2]
      rw [fA_le t ht'.le, gA_le t ht'.le]
      exact ⟨(dLII t ht).1.congr_of_eventuallyEq (fA_evl t ht'),
        (dLII t ht).2.congr_of_eventuallyEq (gA_evl t ht')⟩
    · exact ⟨(dIIIf t ht).congr_deriv (by field_simp; ring),
        (dIIIg t ht).congr_deriv (by field_simp; ring)⟩
    · have ht' : θ / 2 < t := by linarith [ht.1]
      have hm : θ - t ∈ Ioo φ ψ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [fA_gt t ht', gA_gt t ht']
      exact ⟨(((dLII _ hm).2.comp_const_sub θ t).congr_of_eventuallyEq (fA_evr t ht')).congr_deriv
          (by ring),
        (((dLII _ hm).1.comp_const_sub θ t).congr_of_eventuallyEq (gA_evr t ht')).congr_deriv
          (by ring)⟩
    · have ht' : θ / 2 < t := by linarith [ht.1]
      have hm : θ - t ∈ Ioo 0 φ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [fA_gt t ht', gA_gt t ht']
      exact ⟨(((dLI _ hm).2.comp_const_sub θ t).congr_of_eventuallyEq (fA_evr t ht')).congr_deriv
          (by ring),
        (((dLI _ hm).1.comp_const_sub θ t).congr_of_eventuallyEq (gA_evr t ht')).congr_deriv
          (by ring)⟩
  -- By Proposition 10.2.2, these are the arms of the five-phase arm.
  obtain ⟨-, huniq⟩ := prop1022_existsUnique h0 h1 hφ hφψ hψ
  have hf5 := g107_continuous_fiveArm h0 h1 hφ hφψ hψ
  have hFe : ∀ t ∈ D, F t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) t := fun t ht => by
    rw [← fA_le t ht.2]; exact (huniq fA gA A t ⟨ht.1, by linarith [ht.2]⟩).1
  have hGe : ∀ t ∈ D, G t = fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - t) := fun t ht => by
    rw [← gA_le t ht.2]; exact (huniq fA gA A t ⟨ht.1, by linarith [ht.2]⟩).2
  have hP : ContDiffOn ℝ 1 (fivePath θ φ ψ) D := (g107_contDiff_innerCorner hs hf5).contDiffOn
  have hEq : ∀ t ∈ D, q t = fivePath θ φ ψ t :=
    g107_eqOn_of_arms hs hq hP
      (fun t ht => by
        rw [← hFdef, hFe t ht, fivePath,
          g107_armF_innerCorner hs hf5 (uniqueDiffOn_Icc (by linarith) t ht)])
      (fun t ht => by
        rw [← hGdef, hGe t ht, fivePath,
          g107_armG_innerCorner hs hf5 (uniqueDiffOn_Icc (by linarith) t ht)])
      (hq0.trans (innerCorner_zero θ _).symm)
  intro t ht
  rcases le_total t (θ / 2) with e | e
  · exact hEq t ⟨ht.1, e⟩
  · have hm := hmir (θ - t) ⟨by linarith [ht.2], by linarith⟩
    rw [sub_sub_cancel] at hm
    have hmq : mirrorR θ q = mirrorR θ (fivePath θ φ ψ) := by
      funext z; simp only [mirrorR, hEq (θ / 2) ⟨by linarith, le_rfl⟩]
    rw [hm, hEq (θ - t) ⟨by linarith [ht.2], by linarith⟩, hmq, fivePath,
      ← g107_mirror_innerCorner hs hf5 (θ - t), sub_sub_cancel]

/-- (C3) only depends on the values of `q` on `[0, θ/2]`. -/
theorem g107_shootC3_congr {φ ψ : ℝ} (hφ : φ ∈ Icc 0 (θ / 2)) (hψ : ψ ∈ Icc 0 (θ / 2))
    {q p : ℝ → ℝ²} (hqp : ∀ t ∈ Icc 0 (θ / 2), q t = p t) :
    ShootC3 θ φ ψ q ↔ ShootC3 θ φ ψ p := by
  have hd : derivWithin q (Icc 0 (θ / 2)) ψ = derivWithin p (Icc 0 (θ / 2)) ψ :=
    derivWithin_congr (fun t ht => hqp t ht) (hqp ψ hψ)
  have hθ : θ / 2 ∈ Icc 0 (θ / 2) := ⟨hψ.1.trans hψ.2, le_rfl⟩
  have hm : mirrorR θ q = mirrorR θ p := by
    funext z; simp only [mirrorR, hqp (θ / 2) hθ]
  have he : tailED θ (Icc 0 (θ / 2)) q ψ = tailED θ (Icc 0 (θ / 2)) p ψ := by
    simp only [tailED, cBe, cornerY, armG, hd, hqp ψ hψ]
  rw [ShootC3, ShootC3, hm, he, hqp φ hφ]

/-! ## The solution of the shooting problem -/

/-- **A solution of (C1)–(C3) is the five-phase sofa's path** (Theorem 10.7.1(b)): for
`φ* < θ ≤ π/2`, every five-phase branch with cuts `φ, ψ` satisfying (C1)–(C3) has
`(φ, ψ, λ) = fivePhaseConstants θ` (`λ = lamOf θ φ ψ`), the solution of Theorem 10.5.1, and is the
corner path `fivePath θ φ ψ` on `[0, θ]`. -/
theorem g107_five_solution (hθ : φStar < θ) (h1 : θ ≤ π / 2) {φ ψ : ℝ} {q : ℝ → ℝ²}
    (hB : IsFiveBranch θ φ ψ q) (hS : Shooting θ φ ψ q) :
    (φ, ψ, lamOf θ φ ψ) = fivePhaseConstants θ ∧ ∀ t ∈ Icc 0 θ, q t = fivePath θ φ ψ t := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  have hEq := g107_five_unique h0 h1 hB hS.1 hS.2.1
  have hφm : φ ∈ Icc 0 (θ / 2) := ⟨hB.hφ.le, (hB.hφψ.trans hB.hψ).le⟩
  have hψm : ψ ∈ Icc 0 (θ / 2) := ⟨(hB.hφ.trans hB.hφψ).le, hB.hψ.le⟩
  have hC3 : ShootC3 θ φ ψ (fivePath θ φ ψ) :=
    (g107_shootC3_congr hφm hψm fun t ht => hEq t ⟨ht.1, by linarith [ht.2]⟩).1 hS.2.2
  have hM := (g107_fivePath_C3_iff h0 h1 hB.hφ hB.hφψ hB.hψ).1 hC3
  have hroot : acuteTriple θ (φ, ψ, lamOf θ φ ψ) :=
    ⟨hB.hφ, hB.hφψ, hB.hψ, (junction_iff h0 h1 hB.hφ hB.hφψ hB.hψ).2 rfl, hM⟩
  exact ⟨(acuteParameters.fiveUnique θ hθ h1).unique hroot (prop1052_matching hθ h1).2, hEq⟩

/-- The constants of Theorem 10.5.1 have `0 < φ < ψ < θ/2` and `λ = lamOf θ φ ψ`. -/
theorem g107_fiveConstants (hθ : φStar < θ) (h1 : θ ≤ π / 2) :
    0 < (fivePhaseConstants θ).1 ∧ (fivePhaseConstants θ).1 < (fivePhaseConstants θ).2.1 ∧
      (fivePhaseConstants θ).2.1 < θ / 2 ∧
      (fivePhaseConstants θ).2.2 = lamOf θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  obtain ⟨hφ, hφψ, hψ, hJ, -⟩ := (prop1052_matching hθ h1).2
  exact ⟨hφ, hφψ, hψ, (junction_iff h0 h1 hφ hφψ hψ).1 hJ⟩

/-- **The five-phase sofa's path solves (C1)–(C3)** (Theorem 10.7.1(b)): at the
constants of Theorem 10.5.1, `fivePath` is a five-phase branch satisfying (C1)–(C3). -/
theorem g107_fivePath_solution (hθ : φStar < θ) (h1 : θ ≤ π / 2) :
    IsFiveBranch θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePath θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1) ∧
      Shooting θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (fivePath θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1) := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  obtain ⟨hφ, hφψ, hψ, hl⟩ := g107_fiveConstants hθ h1
  have hM := (prop1052_matching hθ h1).2.2.2.2.2
  rw [hl] at hM
  exact ⟨g107_fivePath_isFiveBranch h0 h1 hφ hφψ hψ, g107_fivePath_C1 h0 h1 hφ hφψ hψ,
    g107_fivePath_C2 h0 h1 hφ hφψ hψ, (g107_fivePath_C3_iff h0 h1 hφ hφψ hψ).2 hM⟩

/-! ## Identification with the five-phase cap and with `G_θ` -/

/-- **`q = q_K + (τ, 0)` and `S(q) = G_θ + (τ, 0)`** (Theorem 10.7.1(b)): if
`(φ, ψ, lamOf θ φ ψ)` is the solution of Theorem 10.5.1 and `K` is the five-phase cap with cuts
`φ, ψ` normalized by `y(0) = (0, 1)` (Definition 10.2.3; it exists and is unique by
Proposition 10.5.2), then `fivePath θ φ ψ = q_K + (τ, 0)` on `[0, θ]`, and for every path `q`
equal to it on `[0, θ]`, `S(q) = (K ∖ N(K)) + (τ, 0)` and `S(q) = G θ` (the specification's
`G θ` is the paper's `G_θ` in the frame `y(0) = (τ, 1)`). By Lemma 10.7.4. -/
theorem g107_five_cap (hθ : φStar < θ) (h1 : θ ≤ π / 2) {φ ψ : ℝ}
    (hc : (φ, ψ, lamOf θ φ ψ) = fivePhaseConstants θ) {K : Set ℝ²}
    (hK : IsFivePhaseCap θ φ ψ K) (hy : outerC θ K 0 = FiveSofa.pt 0 1) :
    (∀ t ∈ Icc 0 θ, fivePath θ φ ψ t = innerC θ K t + !₂[tan (θ / 2), 0]) ∧
      ∀ q : ℝ → ℝ², (∀ t ∈ Icc 0 θ, q t = fivePath θ φ ψ t) →
        sofa θ q = (· + !₂[tan (θ / 2), 0]) '' (K \ nicheθ θ θ K) ∧ sofa θ q = G θ := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hroot : GerverTypeRoot θ φ ψ (lamOf θ φ ψ) := by
    have := (prop1052_matching hθ h1).2
    rw [← hc] at this
    exact this
  have S : FiveSofa.RA.Setup θ φ ψ (lamOf θ φ ψ) :=
    ⟨h0, h1, acuteParameters.admissible θ hθ h1 _ _ _ hroot⟩
  have hKeq := (prop1052_cap_translate (θ := θ) (φ := φ) (ψ := ψ)).2.1 K hK hy
  have hcap := S.isCapθ_fiveCap
  have e2 : ∀ t ∈ Icc 0 θ, fivePath θ φ ψ t = innerC θ (fiveCap θ φ ψ (lamOf θ φ ψ)) t :=
    fun t ht => by rw [S.innerC_fiveCap ht, fivePath, g107_innerCorner_eq]; rfl
  have e1 : ∀ t, innerC θ K t =
      innerC θ (fiveCap θ φ ψ (lamOf θ φ ψ)) t + FiveSofa.pt (-tan (θ / 2)) 0 := fun t => by
    rw [hKeq, innerC, innerC, t813cap_outerC_translate hcap.isCompact hcap.nonempty hs]
    abel
  have e3 : (· + !₂[tan (θ / 2), 0]) '' K = fiveCap θ φ ψ (lamOf θ φ ψ) := by
    rw [hKeq, image_image]
    conv_rhs => rw [← image_id (fiveCap θ φ ψ (lamOf θ φ ψ))]
    congr 1
    funext x
    ext i
    fin_cases i <;> simp [FiveSofa.pt]
  refine ⟨fun t ht => ?_, fun q hq => ?_⟩
  · rw [e2 t ht, e1 t]
    ext i
    fin_cases i <;> simp [FiveSofa.pt]
  · have hs' := (lemma1074_capθ h0 h1 hcap fun t ht => (hq t ht).trans (e2 t ht)).2
    refine ⟨?_, ?_⟩
    · rw [hs', ← e3]
      exact sdiff_nicheθ_image_add_horiz hK.cap.isCompact hK.cap.nonempty _
    · rw [hs', ← S.fivePhaseSofa_eq, G, if_neg (not_le.2 hθ), ← hc]

end AngledSofa.Paper.G107
