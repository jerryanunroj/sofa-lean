import SofaProof.AcuteMono.Joint
import SofaProof.FivePhase.HalfMoment
import SofaProof.FivePhase.EdgeZero
import SofaProof.FivePhase.Boundary
import SofaProof.FivePhase.StepThree
import SofaProof.FivePhase.Main
import SofaProof.ObtuseFive.Continuity
import SofaProof.PhiStar

/-!
# Continuity of the five-phase constants in the angle

For `φ* < θ ≤ π / 2` the constants `c(θ) = fivePhaseConstants θ` are the unique solution of the
cut equations `N = T = 0` in the open triangle (Theorem 10.5.1, Proposition 10.5.2), with
`λ = lamOf θ φ ψ`.  We prove that `c` is continuous on `(φ*, π/2]`, from uniqueness and
compactness (no implicit function theorem):

* the solution lies strictly below the edge `φ + ψ = θ / 2` (`fivePhaseConstants_sum_lt`):
  along the graph `T = 0` of Section A.2.1, `N` changes sign before the graph first meets the
  edge (Section A.3), and the solution is unique;
* limits of solutions at angles `θₙ → θ` solve `N = T = 0` at `θ` (joint continuity, `Joint`),
  and cannot lie on the boundary of the triangle: `N(0,0) < 0`, `T(0, ψ) > 0`, `T(ψ, ψ) < 0`,
  and `N > 0` where `T = 0` meets `φ + ψ = θ / 2`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase

/-! ## The solution lies below the edge `φ + ψ = H` -/

section Below

variable {H : ℝ} {N T : ℝ → ℝ → ℝ} (hyp : Skeleton.Hyp H N T)
include hyp

/-- The skeleton argument, stopped at the first meeting of the graph `T = 0` with the edge
`φ + ψ = H`: there is a solution of `N = T = 0` with `φ + ψ < H`. -/
theorem Skeleton.exists_root_below :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 + p.2 < H ∧ N p.1 p.2 = 0 ∧ T p.1 p.2 = 0 := by
  have hH := hyp.pos
  obtain ⟨ψb, hψb0, hψbH, hsumb⟩ := Skeleton.exists_boundary hyp
  set h : ℝ → ℝ := fun ψ => Skeleton.Φ T ψ + ψ - H with hh
  have hhc : ContinuousOn h (Ioo 0 H) :=
    ((Skeleton.continuousOn_Φ hyp).add continuousOn_id).sub continuousOn_const
  have hsmall : ∀ ψ, 0 < ψ → ψ ≤ H / 2 → h ψ < 0 := fun ψ h0 h1 => by
    have := (Skeleton.Φ_spec hyp h0 (by linarith)).1.2
    simp only [hh]; linarith
  have hb : h ψb = 0 := by simp only [hh]; linarith
  have hψb2 : H / 2 < ψb := by
    by_contra hn; push Not at hn; linarith [hsmall ψb hψb0 hn]
  have hsub : Icc (H / 2) ψb ⊆ Ioo 0 H := Icc_subset_Ioo (by linarith) hψbH
  have hhc' : ContinuousOn h (Icc (H / 2) ψb) := hhc.mono hsub
  -- the first meeting with the edge
  set K := Icc (H / 2) ψb ∩ h ⁻¹' Ici 0 with hK
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hhc'.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  have hKne : K.Nonempty := ⟨ψb, ⟨⟨hψb2.le, le_rfl⟩, by simp [hb]⟩⟩
  obtain ⟨ψ₁, ⟨hψ₁I, hψ₁h⟩, hψ₁min⟩ := hKc.exists_isLeast hKne
  have hψ₁h : 0 ≤ h ψ₁ := hψ₁h
  have hψ₁0 : 0 < ψ₁ := by linarith [hψ₁I.1]
  have hψ₁H : ψ₁ < H := by linarith [hψ₁I.2]
  -- `h < 0` before `ψ₁`
  have hbefore : ∀ ψ, 0 < ψ → ψ < ψ₁ → h ψ < 0 := by
    intro ψ h0 h1
    rcases le_or_gt ψ (H / 2) with h2 | h2
    · exact hsmall ψ h0 h2
    · by_contra hn
      push Not at hn
      have : ψ₁ ≤ ψ := hψ₁min ⟨⟨h2.le, by linarith [hψ₁I.2]⟩, hn⟩
      linarith
  have hψ₁e : h ψ₁ = 0 := by
    rcases hψ₁h.lt_or_eq with hp | he
    · exfalso
      have hlt : H / 2 < ψ₁ := by
        rcases hψ₁I.1.lt_or_eq with h' | h'
        · exact h'
        · exfalso; rw [← h'] at hp; linarith [hsmall (H / 2) (by linarith) le_rfl]
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hlt.le (hhc.mono
        (Icc_subset_Ioo (by linarith) hψ₁H)) ⟨(hsmall (H / 2) (by linarith) le_rfl).le, hp.le⟩
      rcases hy.2.lt_or_eq with hy' | hy'
      · linarith [hbefore y (by linarith [hy.1]) hy']
      · rw [hy'] at hy0; linarith
    · exact he.symm
  have hsum1 : Skeleton.Φ T ψ₁ + ψ₁ = H := by simp only [hh] at hψ₁e; linarith
  obtain ⟨⟨hΦ10, hΦ1⟩, hT1⟩ := Skeleton.Φ_spec hyp hψ₁0 hψ₁H
  have hpos : 0 < N (Skeleton.Φ T ψ₁) ψ₁ := hyp.boundary _ _ hΦ10 hΦ1 hsum1 hT1
  obtain ⟨a, ha0, haH, hneg⟩ := Skeleton.exists_neg hyp
  have hapsi : a < ψ₁ := by
    by_contra hn
    push Not at hn
    linarith [hneg ψ₁ hψ₁0 hn]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hapsi.le
    ((Skeleton.continuousOn_hN hyp).mono (Icc_subset_Ioo ha0 hψ₁H))
    ⟨(hneg a ha0 le_rfl).le, hpos.le⟩
  have hzψ : z < ψ₁ := by
    rcases hz.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso; simp only at hz0; rw [h'] at hz0; linarith
  have hz0' : 0 < z := by linarith [hz.1]
  obtain ⟨⟨hΦz0, hΦz⟩, hTz⟩ := Skeleton.Φ_spec hyp hz0' (by linarith)
  have hhz := hbefore z hz0' hzψ
  simp only [hh] at hhz
  exact ⟨(Skeleton.Φ T z, z), hΦz0, hΦz, by simp only; linarith, hz0, hTz⟩

end Below

/-! ## The Appendix A hypotheses at a fixed angle -/

theorem zeta_hyp {θ : ℝ} (h₀ : φStar < θ) :
    θ < π / 2 → θ * (cos θ / sin θ) - log (1 + 2 * cos θ - cos θ ^ 2) < 0 :=
  fun h₁ => zeta_neg_of_gt θ h₀ h₁

/-- The hypotheses of the skeleton argument, all proved (Appendix A). -/
theorem skeletonHyp_of_gt {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    Skeleton.Hyp (θ / 2) (Nres θ) (Tres θ) := by
  have hθ₀ : 0 < θ := φStar_pos'.trans h₀
  exact skeletonHyp hθ₀ h₁ (zeta_hyp h₀) (stepThree hθ₀ h₁)
    (edgeZero_of_halfMoment hθ₀ h₁ (halfMoment hθ₀ h₁ (zeta_hyp h₀))) (boundarySign hθ₀ h₁)
    (upwardCrossing hθ₀ h₁)

theorem existsUnique_acuteTriple {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    ∃! c, acuteTriple θ c :=
  existsUnique_acuteTriple_of_hyp h₁ (skeletonHyp_of_gt h₀ h₁)

theorem acuteTriple_fivePhaseConstants {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    acuteTriple θ (fivePhaseConstants θ) :=
  Classical.epsilon_spec (existsUnique_acuteTriple h₀ h₁).exists

/-- The relation solved by the cuts: inside the triangle, strictly below the edge
`φ + ψ = θ / 2`, with `N = T = 0`. -/
def CutRoot (θ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < p.2 ∧ p.1 + p.2 < θ / 2 ∧ Nres θ p.1 p.2 = 0 ∧ Tres θ p.1 p.2 = 0

/-- The cuts of `c(θ)`. -/
def cuts (θ : ℝ) : ℝ × ℝ := ((fivePhaseConstants θ).1, (fivePhaseConstants θ).2.1)

/-- Every solution of `CutRoot` is the pair of cuts of `c(θ)`, and `c(θ)` carries the constant
`λ = lamOf θ φ ψ` of (P). -/
theorem cutRoot_eq {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) {p : ℝ × ℝ}
    (hp : CutRoot θ p) : p = cuts θ ∧
      (fivePhaseConstants θ).2.2 = lamOf θ (cuts θ).1 (cuts θ).2 := by
  have hθ₀ : 0 < θ := φStar_pos'.trans h₀
  obtain ⟨hp1, hp2, hp3, hN, hT⟩ := hp
  have hcs : CutSystem θ p.1 p.2 :=
    (cutSystem_iff hθ₀ h₁ _ _).mpr ⟨hp1, hp2, by linarith, hN, hT⟩
  have hc := acuteTriple_fivePhaseConstants h₀ h₁
  have e := (existsUnique_acuteTriple h₀ h₁).unique
    ((acuteTriple_iff h₁ (p.1, p.2, lamOf θ p.1 p.2)).mpr ⟨hcs, rfl⟩) hc
  have hl := ((acuteTriple_iff h₁ _).mp hc).2
  refine ⟨?_, hl⟩
  unfold cuts
  rw [← e]

/-- **The cuts lie strictly below the edge `φ + ψ = θ / 2`** (Section A.3), and solve
`N = T = 0`. -/
theorem cutRoot_cuts {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) : CutRoot θ (cuts θ) := by
  obtain ⟨p, hp⟩ := Skeleton.exists_root_below (skeletonHyp_of_gt h₀ h₁)
  have := (cutRoot_eq h₀ h₁ hp).1
  rw [← this]; exact hp

theorem fivePhaseConstants_sum_lt {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    (fivePhaseConstants θ).1 + (fivePhaseConstants θ).2.1 < θ / 2 :=
  (cutRoot_cuts h₀ h₁).2.2.1

/-! ## Continuity of the cuts -/

/-- The closed set containing the solutions at all angles of `[φ*, π/2]`. -/
def CutClosed : Set (ℝ × ℝ × ℝ) :=
  {q | φStar ≤ q.1 ∧ q.1 ≤ π / 2 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.1 + q.2.2 ≤ q.1 / 2}

theorem isClosed_cutClosed : IsClosed CutClosed := by
  have c1 : Continuous fun q : ℝ × ℝ × ℝ => q.1 := continuous_fst
  have c2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
  exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
    ((isClosed_le continuous_const c2).inter ((isClosed_le c2 c3).inter
      (isClosed_le (c2.add c3) (c1.div_const 2)))))

theorem mem_Dom_of {q : ℝ × ℝ × ℝ} (hq : q ∈ CutClosed) (hθ : φStar < q.1) : q ∈ Dom := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hq
  have := φStar_pos'
  exact ⟨by linarith, by linarith [pi_pos], h3, h4, by linarith, by linarith⟩

/-- **Continuity of the cuts** on `(φ*, π/2]`. -/
theorem continuousOn_cuts : ContinuousOn cuts (Ioc φStar (π / 2)) := by
  refine ObtuseFive.continuousOn_of_unique_root (K := Icc 0 (π / 4) ×ˢ Icc 0 (π / 4))
    (R := CutRoot) (isCompact_Icc.prod isCompact_Icc)
    (fun θ hθ => cutRoot_cuts hθ.1 hθ.2) (fun θ hθ c hc => (cutRoot_eq hθ.1 hθ.2 hc).1) ?_ ?_
  · rintro θ hθ c ⟨h1, h2, h3, -, -⟩
    exact ⟨⟨h1.le, by linarith [hθ.2]⟩, ⟨by linarith, by linarith [hθ.2]⟩⟩
  · intro θ hθ c hc
    set A := {p : ℝ × ℝ × ℝ | p.1 ∈ Ioc φStar (π / 2) ∧ CutRoot p.1 p.2} with hA
    have hAC : A ⊆ CutClosed := by
      rintro ⟨t, φ, ψ⟩ ⟨ht, h1, h2, h3, -, -⟩
      exact ⟨ht.1.le, ht.2, h1.le, h2.le, h3.le⟩
    have hAD : A ⊆ Dom := fun q hq => mem_Dom_of (hAC hq) hq.1.1
    have hqC : (θ, c) ∈ CutClosed :=
      closure_minimal hAC isClosed_cutClosed hc
    have hqD : (θ, c) ∈ Dom := mem_Dom_of hqC hθ.1
    have hzero : ∀ F : ℝ × ℝ × ℝ → ℝ, ContinuousOn F Dom → (∀ q ∈ A, F q = 0) →
        F (θ, c) = 0 := by
      intro F hF hFA
      have h := ((hF _ hqD).mono hAD).mem_closure_image hc
      have himg : F '' A ⊆ {0} := by
        rintro _ ⟨q, hq, rfl⟩; exact hFA q hq
      exact closure_minimal himg isClosed_singleton h
    have hN : Nres θ c.1 c.2 = 0 :=
      hzero _ continuousOn_Nres_Dom (fun q hq => hq.2.2.2.2.1)
    have hT : Tres θ c.1 c.2 = 0 :=
      hzero _ continuousOn_Tres_Dom (fun q hq => hq.2.2.2.2.2)
    obtain ⟨-, hθ2, hc1, hc12, hcs⟩ := hqC
    simp only at hθ2 hc1 hc12 hcs
    have hyp := skeletonHyp_of_gt hθ.1 hθ.2
    have hθ₀ : 0 < θ := φStar_pos'.trans hθ.1
    -- exclude the boundary of the triangle
    have hc2 : 0 < c.2 := by
      rcases hc12.lt_or_eq with h | h
      · linarith
      · by_contra hn
        have e1 : c.2 = 0 := by linarith
        have e2 : c.1 = 0 := by linarith
        rw [e2, e1] at hN
        linarith [hyp.origin]
    have hc1' : 0 < c.1 := by
      rcases hc1.lt_or_eq with h | h
      · exact h
      · exfalso
        have := hyp.edge c.2 hc2 (by linarith)
        rw [h] at this
        linarith
    have hc12' : c.1 < c.2 := by
      rcases hc12.lt_or_eq with h | h
      · exact h
      · exfalso
        have := hyp.diag c.2 hc2 (by linarith)
        rw [h] at hT
        linarith
    have hcs' : c.1 + c.2 < θ / 2 := by
      rcases hcs.lt_or_eq with h | h
      · exact h
      · exfalso
        have := hyp.boundary c.1 c.2 hc1' hc12' h hT
        linarith
    exact ⟨hc1', hc12', hcs', hN, hT⟩

/-! ## Continuity of the constant `λ` and of `c(θ)` -/

/-- The domain on which `lamOf` is continuous. -/
def DomPos : Set (ℝ × ℝ × ℝ) := Dom ∩ {q | 0 < q.2.1 ∧ q.1 < π / 2 + 1}

theorem continuousOn_lamOf :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => lamOf q.1 q.2.1 q.2.2) DomPos := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun q : DomPos => (q : ℝ × ℝ × ℝ).1) :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun q : DomPos => (q : ℝ × ℝ × ℝ).2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have h3 : Continuous (fun q : DomPos => (q : ℝ × ℝ × ℝ).2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hs : ∀ q : DomPos, sin (q : ℝ × ℝ × ℝ).1 ≠ 0 := fun q => sin_ne_of_mem_Dom q.2.1
  have hB := continuous_Bcoef' h1 hs h2 h3 (x := fun q => (q : ℝ × ℝ × ℝ).1 - (q : ℝ × ℝ × ℝ).2.1)
    (by fun_prop)
  have hC := continuous_Ccoef' h1 hs h2 h3 (x := fun q => (q : ℝ × ℝ × ℝ).1 - (q : ℝ × ℝ × ℝ).2.1)
    (by fun_prop)
  have htan : Continuous fun q : DomPos => tan ((q : ℝ × ℝ × ℝ).1 / 2) := by
    refine continuousOn_tan.comp_continuous (by fun_prop) fun q => ?_
    obtain ⟨⟨h0, hπ, -⟩, -⟩ := q.2
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> linarith [pi_pos]
  have hsl : ∀ q : DomPos, sin ((q : ℝ × ℝ × ℝ).1 - (q : ℝ × ℝ × ℝ).2.1) -
      Bcoef (q : ℝ × ℝ × ℝ).1 (q : ℝ × ℝ × ℝ).2.1 (q : ℝ × ℝ × ℝ).2.2
        ((q : ℝ × ℝ × ℝ).1 - (q : ℝ × ℝ × ℝ).2.1) * sin (q : ℝ × ℝ × ℝ).2.1 ≠ 0 :=
    fun q => (slope_pos_of_mem_Dom q.2.1).ne'
  have hsφ : ∀ q : DomPos, sin (q : ℝ × ℝ × ℝ).2.1 ≠ 0 := by
    intro q
    obtain ⟨⟨h0, hπ, -, -, -, h6⟩, h7, -⟩ := q.2
    exact (sin_pos_of_pos_of_lt_pi h7 (by linarith)).ne'
  have h2s : ∀ q : DomPos, 2 * sin (q : ℝ × ℝ × ℝ).1 ≠ 0 :=
    fun q => mul_ne_zero two_ne_zero (hs q)
  unfold lamOf
  refine Continuous.div ?_ (by fun_prop) hsφ
  refine Continuous.sub (htan.add (Continuous.div (by fun_prop) (by fun_prop) hsl))
    (Continuous.div (by fun_prop) (by fun_prop) h2s)

/-- `c(θ)` in terms of its cuts. -/
theorem fivePhaseConstants_eq {θ : ℝ} (h₀ : φStar < θ) (h₁ : θ ≤ π / 2) :
    fivePhaseConstants θ = ((cuts θ).1, (cuts θ).2, lamOf θ (cuts θ).1 (cuts θ).2) := by
  rw [← (cutRoot_eq h₀ h₁ (cutRoot_cuts h₀ h₁)).2]
  rfl

/-- **Continuity of the five-phase constants** `c(θ) = fivePhaseConstants θ` on `(φ*, π/2]`
(Theorem 10.5.1, Proposition 10.5.2; uniqueness plus compactness), including the right
endpoint `π/2`. `ConstDiff` proves continuity and differentiability on the open interval. -/
theorem continuousOn_fivePhaseConstants_Ioc :
    ContinuousOn fivePhaseConstants (Ioc φStar (π / 2)) := by
  have hc := continuousOn_cuts
  have hq : ContinuousOn (fun θ => (θ, (cuts θ).1, (cuts θ).2)) (Ioc φStar (π / 2)) :=
    continuousOn_id.prodMk ((continuous_fst.comp_continuousOn hc).prodMk
      (continuous_snd.comp_continuousOn hc))
  have hmap : MapsTo (fun θ => (θ, (cuts θ).1, (cuts θ).2)) (Ioc φStar (π / 2)) DomPos := by
    intro θ hθ
    obtain ⟨h1, h2, h3, -, -⟩ := cutRoot_cuts hθ.1 hθ.2
    have := φStar_pos'
    refine ⟨mem_Dom_of ⟨hθ.1.le, hθ.2, h1.le, h2.le, h3.le⟩ hθ.1, h1, ?_⟩
    simp only; linarith [hθ.2]
  have hl := continuousOn_lamOf.comp hq hmap
  refine ((continuous_fst.comp_continuousOn hc).prodMk
    ((continuous_snd.comp_continuousOn hc).prodMk hl)).congr fun θ hθ => ?_
  exact fivePhaseConstants_eq hθ.1 hθ.2

end AngledSofa.AcuteMono
