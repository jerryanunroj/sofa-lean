import SofaProof.ObtuseMono.ObtuseArmSmooth2
import SofaProof.AcuteMono.ArmFamily

/-!
# The obtuse five-phase arm along the branch: continuity

Along the branch `π/2 < θ < θ₂`, `θ ≠ θ₁`, the arm `armO θ x` is jointly continuous in `(θ, x)`
(`continuousAt_armO`).  Near such an angle the type of the arm is fixed (Gerver type before
`θ₁`, obtuse type after: `ObtuseParameters.before`, `.after`), the arm is a nested comparison of
the phase formulas `armQ j (γ(θ), x)` (`armO_eq_phase`), and the phase formulas agree at the
breakpoints because `armO θ` is continuous in `x` (`OSetup.hf`; `agree_right`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology ObtuseFive
open AcuteMono (continuousAt_ite_le eventually_le_iff)

/-- Two functions that agree on a right neighborhood of `b` and are continuous at `b` agree at
`b`. -/
theorem agree_right {g B : ℝ → ℝ} {b b' : ℝ} (hbb : b < b') (hg : ContinuousAt g b)
    (hB : ContinuousAt B b) (h : ∀ x ∈ Ioo b b', g x = B x) : g b = B b := by
  have h1 : Tendsto g (𝓝[>] b) (𝓝 (g b)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] b) (𝓝 (B b)) := by
    refine (hB.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hbb] with x hx using (h x hx).symm
  exact tendsto_nhds_unique h1 h2

/-- The Gerver-type selection. -/
theorem armQ_phO_G {θ x : ℝ} (h : (obtuseFivePhaseConstants θ).2.1 < θ / 2) :
    armQ (phO θ x) (gamO θ, x) =
      if x ≤ (obtuseFivePhaseConstants θ).1 then armQ 0 (gamO θ, x)
      else if x ≤ θ - (obtuseFivePhaseConstants θ).2.1 then armQ 1 (gamO θ, x)
      else if x ≤ θ - (obtuseFivePhaseConstants θ).1 then armQ 2 (gamO θ, x)
      else armQ 3 (gamO θ, x) := by
  unfold phO phG; rw [if_pos h]; split_ifs <;> rfl

/-- The obtuse-type selection. -/
theorem armQ_phO_T {θ x : ℝ} (h : ¬ (obtuseFivePhaseConstants θ).2.1 < θ / 2) :
    armQ (phO θ x) (gamO θ, x) =
      if x ≤ (obtuseFivePhaseConstants θ).1 then armQ 0 (gamO θ, x)
      else if x ≤ θ - (obtuseFivePhaseConstants θ).2.1 then armQ 1 (gamO θ, x)
      else if x ≤ (obtuseFivePhaseConstants θ).2.1 then armQ 4 (gamO θ, x)
      else if x ≤ θ - (obtuseFivePhaseConstants θ).1 then armQ 5 (gamO θ, x)
      else armQ 3 (gamO θ, x) := by
  unfold phO phT; rw [if_neg h]; split_ifs <;> rfl

section Branch

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po

theorem type_cases {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) (hne : θ ≠ θ₁) :
    (obtuseFivePhaseConstants θ).2.1 < θ / 2 ∨ θ / 2 < (obtuseFivePhaseConstants θ).2.1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (po.before θ ⟨hθ.1.le, h⟩)
  · exact Or.inr (po.after θ ⟨h, hθ.2⟩)

theorem continuousAt_obtuseConst {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    ContinuousAt obtuseFivePhaseConstants θ :=
  po.branch.1.continuousAt (Ico_mem_nhds hθ.1 hθ.2)

theorem continuousAt_gamO {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) : ContinuousAt gamO θ :=
  continuousAt_id.prodMk (continuousAt_obtuseConst po hθ)

include hfv

/-- The phase formulas are jointly continuous along the family. -/
theorem continuousAt_armQ_fam (j : Fin 6) {θ x : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    ContinuousAt (fun q : ℝ × ℝ => armQ j (gamO q.1, q.2)) (θ, x) := by
  have hW : (gamO θ, x).1.1 ∈ AngW := Ico_sub_W ⟨hθ.1.le, hθ.2⟩
  have hC := (C₀_branch_pos po hfv hθ).ne'
  have hγ : ContinuousAt (fun q : ℝ × ℝ => gamO q.1) (θ, x) :=
    ContinuousAt.comp (x := (θ, x)) (f := Prod.fst) (g := gamO) (continuousAt_gamO po hθ)
      continuousAt_fst
  exact ContinuousAt.comp (g := armQ j) (contDiffAt_armQ j hW hC).continuousAt
    (hγ.prodMk continuousAt_snd)

/-- **The arm is jointly continuous along the branch** off `θ₁`. -/
theorem continuousAt_armO {θ x : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) (hne : θ ≠ θ₁) :
    ContinuousAt (fun q : ℝ × ℝ => armO q.1 q.2) (θ, x) := by
  have OS := oSetup_branch po hfv hθ
  have hc := continuousAt_obtuseConst po hθ
  set φ := (obtuseFivePhaseConstants θ).1 with hφdef
  set ψ := (obtuseFivePhaseConstants θ).2.1 with hψdef
  have hcq : ContinuousAt (fun q : ℝ × ℝ => obtuseFivePhaseConstants q.1) (θ, x) :=
    ContinuousAt.comp (x := (θ, x)) (f := Prod.fst) (g := obtuseFivePhaseConstants) hc
      continuousAt_fst
  have hcφ : ContinuousAt (fun q : ℝ × ℝ => (obtuseFivePhaseConstants q.1).1) (θ, x) :=
    continuous_fst.continuousAt.comp hcq
  have hcψ : ContinuousAt (fun q : ℝ × ℝ => (obtuseFivePhaseConstants q.1).2.1) (θ, x) :=
    continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hcq)
  have hA := fun j => continuousAt_armQ_fam po hfv j (x := x) hθ
  have hAx : ∀ j b, ContinuousAt (fun y => armQ j (gamO θ, y)) b := fun j b =>
    ((continuousAt_armQ_fam po hfv j (x := b) hθ).comp (f := fun y : ℝ => (θ, y))
      (continuousAt_const.prodMk continuousAt_id))
  have hg : ∀ b, ContinuousAt (armO θ) b := fun b => OS.hf.continuousAt
  have hψc : ContinuousAt (fun θ' : ℝ => (obtuseFivePhaseConstants θ').2.1 - θ' / 2) θ :=
    (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hc)).sub
      (continuousAt_id.div_const 2)
  have hq : ContinuousAt (fun q : ℝ × ℝ => q.1) (θ, x) := continuousAt_fst
  rcases type_cases po hθ hne with hT | hT
  · -- Gerver type
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ, x),
        (obtuseFivePhaseConstants q.1).2.1 < q.1 / 2 := by
      have := (hψc.comp hq).eventually (gt_mem_nhds (a := 0) (by simp only [Function.comp]; linarith))
      filter_upwards [this] with q hq'
      simp only [Function.comp] at hq'; linarith
    have hsel : ∀ y, armO θ y = _ := fun y => (armO_eq_phase θ y).trans (armQ_phO_G hT)
    refine ContinuousAt.congr ?_ (by
      filter_upwards [hev] with q hq'
      exact ((armO_eq_phase q.1 q.2).trans (armQ_phO_G hq')).symm)
    have a1 : φ < θ - ψ := OS.φ_lt_θψ
    have a2 : θ - ψ < θ - φ := OS.θψ_lt_θφ
    refine continuousAt_ite_le continuousAt_snd hcφ (hA 0) ?_ ?_
    · refine continuousAt_ite_le continuousAt_snd (continuousAt_fst.sub hcψ) (hA 1) ?_ ?_
      · refine continuousAt_ite_le continuousAt_snd (continuousAt_fst.sub hcφ) (hA 2) (hA 3) ?_
        intro h
        simp only at h ⊢
        rw [h]
        have e1 : armO θ (θ - φ) = armQ 2 (gamO θ, θ - φ) := by
          rw [hsel, if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
        have e2 := agree_right (b' := θ - φ + 1) (by linarith) (hg _) (hAx 3 (θ - φ))
          fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_neg (by linarith [hy.1]),
            if_neg (by linarith [hy.1])]
        rw [← e1, e2]
      · intro h
        simp only at h ⊢
        rw [h, if_pos a2.le]
        have e1 : armO θ (θ - ψ) = armQ 1 (gamO θ, θ - ψ) := by
          rw [hsel, if_neg (by linarith), if_pos le_rfl]
        have e2 := agree_right a2 (hg _) (hAx 2 (θ - ψ))
          fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_neg (by linarith [hy.1]),
            if_pos hy.2.le]
        rw [← e1, e2]
    · intro h
      simp only at h ⊢
      rw [h, if_pos a1.le]
      have e1 : armO θ φ = armQ 0 (gamO θ, φ) := by rw [hsel, if_pos le_rfl]
      have e2 := agree_right a1 (hg _) (hAx 1 φ)
        fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_pos hy.2.le]
      rw [← e1, e2]
  · -- obtuse type
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ, x),
        ¬ (obtuseFivePhaseConstants q.1).2.1 < q.1 / 2 := by
      have := (hψc.comp hq).eventually (lt_mem_nhds (a := 0) (by simp only [Function.comp]; linarith))
      filter_upwards [this] with q hq'
      simp only [Function.comp] at hq'; linarith
    have hT' : ¬ ψ < θ / 2 := not_lt.mpr hT.le
    have hsel : ∀ y, armO θ y = _ := fun y => (armO_eq_phase θ y).trans (armQ_phO_T hT')
    refine ContinuousAt.congr ?_ (by
      filter_upwards [hev] with q hq'
      exact ((armO_eq_phase q.1 q.2).trans (armQ_phO_T hq')).symm)
    have a1 : φ < θ - ψ := OS.φ_lt_θψ
    have a2 : θ - ψ < ψ := by linarith
    have a3 : ψ < θ - φ := OS.hψχ
    refine continuousAt_ite_le continuousAt_snd hcφ (hA 0) ?_ ?_
    · refine continuousAt_ite_le continuousAt_snd (continuousAt_fst.sub hcψ) (hA 1) ?_ ?_
      · refine continuousAt_ite_le continuousAt_snd hcψ (hA 4) ?_ ?_
        · refine continuousAt_ite_le continuousAt_snd (continuousAt_fst.sub hcφ) (hA 5) (hA 3) ?_
          intro h
          simp only at h ⊢
          rw [h]
          have e1 : armO θ (θ - φ) = armQ 5 (gamO θ, θ - φ) := by
            rw [hsel, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
              if_pos le_rfl]
          have e2 := agree_right (b' := θ - φ + 1) (by linarith) (hg _) (hAx 3 (θ - φ))
            fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_neg (by linarith [hy.1]),
              if_neg (by linarith [hy.1]), if_neg (by linarith [hy.1])]
          rw [← e1, e2]
        · intro h
          simp only at h ⊢
          rw [h, if_pos a3.le]
          have e1 : armO θ ψ = armQ 4 (gamO θ, ψ) := by
            rw [hsel, if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
          have e2 := agree_right a3 (hg _) (hAx 5 ψ)
            fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_neg (by linarith [hy.1]),
              if_neg (by linarith [hy.1]), if_pos hy.2.le]
          rw [← e1, e2]
      · intro h
        simp only at h ⊢
        rw [h, if_pos a2.le]
        have e1 : armO θ (θ - ψ) = armQ 1 (gamO θ, θ - ψ) := by
          rw [hsel, if_neg (by linarith), if_pos le_rfl]
        have e2 := agree_right a2 (hg _) (hAx 4 (θ - ψ))
          fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_neg (by linarith [hy.1]),
            if_pos hy.2.le]
        rw [← e1, e2]
    · intro h
      simp only at h ⊢
      rw [h, if_pos a1.le]
      have e1 : armO θ φ = armQ 0 (gamO θ, φ) := by rw [hsel, if_pos le_rfl]
      have e2 := agree_right a1 (hg _) (hAx 1 φ)
        fun y hy => by rw [hsel, if_neg (by linarith [hy.1]), if_pos hy.2.le]
      rw [← e1, e2]

end Branch

end AngledSofa.ObtuseMono
