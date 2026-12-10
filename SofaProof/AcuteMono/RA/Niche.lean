import SofaProof.FiveSofa.Niche
import SofaProof.AcuteMono.RA.Slices

/-!
# The niche of the five-phase cap (Proposition 10.6.6 (iii), Theorem 10.4.1 (S3))

The niche boundary `Σ = E_D|[0, ψ] ∪ q|[φ, θ - φ] ∪ E_B|[θ - ψ, θ]` is the graph of a function
`sigH` over `[E_D(0)₁, E_B(θ)₁]`: the abscissa increases strictly along `E_D`, decreases strictly
along the core, and increases strictly along `E_B`.  The niche `K \ G` is the region between
the floor and this graph (`mem_niche_iff`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory Filter Topology FivePhase

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-! ### The niche boundary is a graph -/

theorem rhoA_lt_one {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : rhoA θ φ ψ lam x < 1 := by
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [← e, S.rhoA_of_mid S.φ_lt_θψ le_rfl]; exact S.Ga_T_lt_one
  rcases le_or_gt x (θ - φ) with h | h
  · rw [S.rhoA_of_IV e h]
    have := S.Ga_le S.mem_T ⟨by linarith [S.mem_T.1], hx.2⟩ e.le
    linarith [S.Ga_T_lt_one]
  · rw [S.rhoA_of_V h]; norm_num

/-- `E_B` moves strictly right on `[θ - ψ, θ]`. -/
theorem EB1_strictMonoOn : StrictMonoOn (EB1 θ 𝔣) (Icc (θ - ψ) θ) := by
  have hpiece : ∀ a b, θ - ψ ≤ a → b ≤ θ → (∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b) →
      StrictMonoOn (EB1 θ 𝔣) (Icc a b) := fun a b ha hb hbr =>
    strictMonoOn_Icc_of_deriv (continuous_EB1 S.hf).continuousOn
      (fun x hx => S.hasDerivAt_EB1 (S.Ioo_not_mem_breaks hx hbr)) fun x hx =>
        mul_pos (by linarith [S.rhoA_lt_one (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩])
          (cos_sub_pos_of_mem S.h0 S.h1 ⟨by linarith [hx.1, S.mem_T.1], by linarith [hx.2]⟩
            (by linarith [hx.1, S.mem_T.1, S.ψθ, S.h0]))
  have hbr : ∀ a b : ℝ, (φ ≤ a ∨ b ≤ φ) → (θ - ψ ≤ a ∨ b ≤ θ - ψ) → (θ - φ ≤ a ∨ b ≤ θ - φ) →
      ∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b := by
    intro a b h1 h2 h3 c hc hcab
    simp only [breaks, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · rcases h1 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h2 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h3 with h | h <;> linarith [hcab.1, hcab.2]
  have h2 := hpiece (θ - ψ) (θ - φ) le_rfl (by linarith [S.φpos])
    (hbr _ _ (Or.inl S.φ_lt_θψ.le) (Or.inl le_rfl) (Or.inr le_rfl))
  have h3 := hpiece (θ - φ) θ S.θψ_lt_θφ.le le_rfl
    (hbr _ _ (Or.inl S.φ_lt_θφ.le) (Or.inl S.θψ_lt_θφ.le) (Or.inl le_rfl))
  exact StrictMonoOn.Icc_glue h2 h3 S.θψ_lt_θφ.le (by linarith [S.φpos])

/-- `E_D` moves strictly right on `[0, ψ]`. -/
theorem ED1_strictMonoOn : StrictMonoOn (ED1 θ 𝔣) (Icc 0 ψ) := by
  intro x hx y hy hxy
  rw [ED1_eq S.hf, ED1_eq S.hf]
  have := S.EB1_strictMonoOn ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : θ - y < θ - x)
  linarith

/-- The inner corner moves strictly left. -/
theorem Q1_strictAntiOn : StrictAntiOn (Q1 θ 𝔣) (Icc 0 θ) :=
  strictAntiOn_Icc_of_deriv (continuous_Q1 S.hf).continuousOn
    (fun t _ => hasDerivAt_Q1 S.hs.ne' S.hf t) fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      have := mul_pos (S.Ga_pos ht' ht.2) (cos_sub_pos_of_mem S.h0 S.h1 ht' ht.1)
      have := mul_pos (S.Fa_pos ht' ht.1) (cos_pos_of_mem S.h0 S.h1 ht' ht.2)
      linarith

theorem mem_core_sub {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : x ∈ Icc 0 θ :=
  ⟨by linarith [hx.1, S.φpos], by linarith [hx.2, S.φpos]⟩

theorem ED1_psi : ED1 θ 𝔣 ψ = Q1 θ 𝔣 (θ - φ) := by
  rw [ED1_eq S.hf, ← S.match1, Q1_sub S.hs.ne' S.hf]

theorem ED2_psi : ED2 θ 𝔣 ψ = Q2 θ 𝔣 (θ - φ) := by
  rw [ED2_eq S.hf, ← S.match2, Q2_sub S.hs.ne' S.hf]

theorem image_ED1 : ED1 θ 𝔣 '' Icc 0 ψ = Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ)) := by
  rw [← S.ED1_psi]
  refine Subset.antisymm S.ED1_strictMonoOn.monotoneOn.image_Icc_subset ?_
  exact intermediate_value_Icc (by linarith [S.φpos, S.φψ]) (continuous_ED1 S.hf).continuousOn

theorem image_Q1 : Q1 θ 𝔣 '' Icc φ (θ - φ) = Icc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ) := by
  refine Subset.antisymm ?_ ?_
  · exact (S.Q1_strictAntiOn.antitoneOn.mono fun x hx => S.mem_core_sub hx).image_Icc_subset
  · exact intermediate_value_Icc' S.φ_lt_θφ.le (continuous_Q1 S.hf).continuousOn

theorem image_EB1 : EB1 θ 𝔣 '' Icc (θ - ψ) θ = Icc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ) := by
  rw [S.match1]
  refine Subset.antisymm S.EB1_strictMonoOn.monotoneOn.image_Icc_subset ?_
  exact intermediate_value_Icc S.θψ_le (continuous_EB1 S.hf).continuousOn

/-- The inverse of the abscissa along `E_D`. -/
def σD (θ φ ψ lam : ℝ) : ℝ → ℝ := Function.invFunOn (ED1 θ (fivePhaseArm θ φ ψ lam)) (Icc 0 ψ)

/-- The inverse of the abscissa along the core. -/
def σQ (θ φ ψ lam : ℝ) : ℝ → ℝ :=
  Function.invFunOn (Q1 θ (fivePhaseArm θ φ ψ lam)) (Icc φ (θ - φ))

/-- The inverse of the abscissa along `E_B`. -/
def σB (θ φ ψ lam : ℝ) : ℝ → ℝ :=
  Function.invFunOn (EB1 θ (fivePhaseArm θ φ ψ lam)) (Icc (θ - ψ) θ)

/-- The height of the niche boundary `Σ` above the abscissa `x`. -/
def sigH (θ φ ψ lam x : ℝ) : ℝ :=
  if x ≤ Q1 θ (fivePhaseArm θ φ ψ lam) (θ - φ) then
    ED2 θ (fivePhaseArm θ φ ψ lam) (σD θ φ ψ lam x)
  else if x ≤ Q1 θ (fivePhaseArm θ φ ψ lam) φ then
    Q2 θ (fivePhaseArm θ φ ψ lam) (σQ θ φ ψ lam x)
  else EB2 θ (fivePhaseArm θ φ ψ lam) (σB θ φ ψ lam x)

theorem σD_spec {x : ℝ} (hx : x ∈ Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ))) :
    σD θ φ ψ lam x ∈ Icc 0 ψ ∧ ED1 θ 𝔣 (σD θ φ ψ lam x) = x := by
  rw [← S.image_ED1] at hx
  exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

theorem σQ_spec {x : ℝ} (hx : x ∈ Icc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ)) :
    σQ θ φ ψ lam x ∈ Icc φ (θ - φ) ∧ Q1 θ 𝔣 (σQ θ φ ψ lam x) = x := by
  rw [← S.image_Q1] at hx
  exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

theorem σB_spec {x : ℝ} (hx : x ∈ Icc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ)) :
    σB θ φ ψ lam x ∈ Icc (θ - ψ) θ ∧ EB1 θ 𝔣 (σB θ φ ψ lam x) = x := by
  rw [← S.image_EB1] at hx
  exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

theorem a1_le_a2 : Q1 θ 𝔣 (θ - φ) ≤ Q1 θ 𝔣 φ :=
  S.Q1_strictAntiOn.antitoneOn S.mem_φ (S.mem_core_sub ⟨S.φ_lt_θφ.le, le_rfl⟩) S.φ_lt_θφ.le

/-- Above every abscissa of `[E_D(0)₁, E_B(θ)₁]` lies a point of `Σ`, and every point below it
lies in a wedge. -/
theorem sigma_point {x : ℝ} (hx : x ∈ Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)) :
    pt x (sigH θ φ ψ lam x) ∈ sigma θ φ ψ lam ∧
      ∀ y < sigH θ φ ψ lam x, ∃ t ∈ Icc 0 θ, InWedge θ 𝔣 t x y := by
  unfold sigH
  split_ifs with h1 h2
  · obtain ⟨hm, he⟩ := S.σD_spec ⟨hx.1, h1⟩
    have hm' : σD θ φ ψ lam x ∈ Icc 0 θ := ⟨hm.1, by linarith [hm.2, S.ψθ, S.h0]⟩
    refine ⟨Or.inl (Or.inl ⟨_, hm, by simp only [he]⟩), fun y hy => ⟨_, hm', ?_⟩⟩
    have hmθ : σD θ φ ψ lam x < θ := by linarith [hm.2, S.ψθ, S.h0]
    have := inWedge_below_ED S.h0 S.h1 hm' hmθ (S.tau_lt_arm_sub hm' hmθ) hy
    rwa [he] at this
  · obtain ⟨hm, he⟩ := S.σQ_spec ⟨(not_le.mp h1).le, h2⟩
    have hm' := S.mem_core_sub hm
    refine ⟨Or.inl (Or.inr ⟨_, hm, by simp only [he]⟩), fun y hy => ⟨_, hm', ?_⟩⟩
    have := inWedge_below_Q S.h0 S.h1 hm' (by linarith [hm.1, S.φpos]) (by linarith [hm.2, S.φpos]) hy
    rwa [he] at this
  · obtain ⟨hm, he⟩ := S.σB_spec ⟨(not_le.mp h2).le, hx.2⟩
    have hm' : σB θ φ ψ lam x ∈ Icc 0 θ := ⟨S.mem_T.1.trans hm.1, hm.2⟩
    refine ⟨Or.inr ⟨_, hm, by simp only [he]⟩, fun y hy => ⟨_, hm', ?_⟩⟩
    have hm0 : 0 < σB θ φ ψ lam x := by linarith [hm.1, S.ψθ, S.h0]
    have := inWedge_below_EB S.h0 S.h1 hm' hm0 (S.tau_lt_arm hm' hm0) hy
    rwa [he] at this

/-- **The vertical slices of the niche** (Proposition 10.6.6 (iii)). -/
theorem mem_niche_iff (hH : FiveHeight θ φ ψ lam) (x y : ℝ) :
    (InCap θ 𝔣 x y ∧ ¬ (InCap θ 𝔣 x y ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ 𝔣 t x y)) ↔
      x ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧ y ∈ Ico 0 (sigH θ φ ψ lam x) := by
  have hθ : θ ∈ Icc (θ - ψ) θ := ⟨by linarith [S.φpos, S.φψ], le_rfl⟩
  have h0ψ : (0 : ℝ) ∈ Icc 0 ψ := ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩
  constructor
  · rintro ⟨hcap, hnot⟩
    have hy0 : 0 ≤ y := hcap.1
    obtain ⟨t, ht, hwt⟩ : ∃ t ∈ Icc 0 θ, InWedge θ 𝔣 t x y := by
      by_contra h
      push Not at h
      exact hnot ⟨hcap, h⟩
    have hxR : x < EB1 θ 𝔣 θ := by
      by_contra hx
      exact S.not_inWedge_of_ge_EB hθ ht (not_lt.mp hx) (by rw [S.EB2_self]; exact hy0) hwt
    have hxL : ED1 θ 𝔣 0 < x := by
      by_contra hx
      exact S.not_inWedge_of_le_ED h0ψ ht (not_lt.mp hx) (by rw [S.ED2_zero]; exact hy0) hwt
    refine ⟨⟨hxL, hxR⟩, hy0, ?_⟩
    obtain ⟨hσ, -⟩ := S.sigma_point ⟨hxL.le, hxR.le⟩
    by_contra hle
    push Not at hle
    apply hnot
    refine ⟨hcap, fun t' ht' => ?_⟩
    have := not_inWedge_up S.h0 S.h1 (h := y - sigH θ φ ψ lam x) ht' (by linarith)
      (S.sigma_not_inWedge hσ ht')
    simp only [pt_zero, pt_one] at this
    rwa [show sigH θ φ ψ lam x + (y - sigH θ φ ψ lam x) = y by ring] at this
  · rintro ⟨hx, hy0, hy⟩
    obtain ⟨hσ, hbelow⟩ := S.sigma_point ⟨hx.1.le, hx.2.le⟩
    have hc := S.sigma_inCap hH hσ
    simp only [pt_zero, pt_one] at hc
    have hcap : InCap θ 𝔣 x y := inCap_down S.h0 S.h1 hy0 hy.le hc
    refine ⟨hcap, fun h => ?_⟩
    obtain ⟨t, ht, hw⟩ := hbelow y hy
    exact h.2 t ht hw

theorem sigH_nonneg (hH : FiveHeight θ φ ψ lam) {x : ℝ}
    (hx : x ∈ Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)) : 0 ≤ sigH θ φ ψ lam x := by
  have hc := S.sigma_inCap hH (S.sigma_point hx).1
  simp only [pt_one] at hc
  exact hc.1

end Setup

end RA

end FiveSofa

end AngledSofa
