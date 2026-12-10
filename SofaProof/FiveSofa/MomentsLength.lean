import SofaProof.FiveSofa.MomentsMiddle
import SofaProof.FiveSofa.BoundsRight
import SofaProof.ObtuseFive.FiveUniqueRed
import SofaProof.RightAngle.GerverParameters
import SofaStatement.GerverAlgebra

/-!
# The length bound `L ≤ H_max` on the Gerver order (Section 16.4.3)

Section 16.4.3, "Continuation from the right angle", argues in three steps.

1. At `π/2` the Gerver length is `L_G < H_max = θ₂/2`.
2. Along the branch `dL/d𝗄 < 0` while `L < H_max`. This uses Lemma 16.3.1, second statement:
   the moving-cut comparison at fixed `L` with `M ≤ L ≤ H_max`.
3. Hence "starting below `H_max`, the branch can never leave this range".

We prove step 1 (`length_right_gerver`) and the topology behind step 3
(`gerverLengthBound_of`). The angle interval `[π/2, θ₂)` is preconnected. Roots continue to
nearby angles (`LocalBranch`), and roots have convergent subsequences (`RootsClosed`). So the
property "some root has `L > H_max`" is locally constant in the angle, provided no Gerver root
lies exactly on `L = H_max`. That one fact is the content of step 2 used here. We state it as
`GerverLengthGap`.

Step 1 uses sofa-formal's enclosure of Gerver's constants (`Sofa.GC.Spec_mem_target`):
`φ + ψ > 0.716`, so `L_G < 0.855`, while `θ₂/2 ≥ π/4 + 1/6 > 0.95`.

Obtuse-order roots satisfy `L < θ/2 < θ₂/2` directly, so every root with `L ≥ θ₂/2` is of
Gerver type.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set Filter Topology FivePhase ObtuseFive

/-- `θ₂ ≥ arccos (-1/3) ≥ π/2 + 1/3`. -/
theorem θ₂_ge : π / 2 + 1 / 3 ≤ θ₂ := by
  have h := theta2Spec_θ₂'.1.1
  have e : arccos (-(1 / 3)) = π - arccos (1 / 3) := arccos_neg _
  have e2 : arccos (1 / 3) = π / 2 - arcsin (1 / 3) := arccos_eq_pi_div_two_sub_arcsin _
  have h0 : 0 ≤ arcsin (1 / 3) := arcsin_nonneg.mpr (by norm_num)
  have h1 : sin (arcsin (1 / 3)) ≤ arcsin (1 / 3) := sin_le h0
  rw [sin_arcsin (by norm_num) (by norm_num)] at h1
  linarith

/-- **The length at the right angle** (Section 16.4.3): a Gerver-order root at `π/2` has
`L < H_max = θ₂/2`. It is Gerver's sofa, with `φ ≈ 0.0392` and `ψ ≈ 0.6813`. -/
theorem length_right_gerver {φ ψ lam : ℝ} (hG : GerverTypeRoot (π / 2) φ ψ lam) :
    π / 2 - ψ - φ < θ₂ / 2 := by
  have hθ₁ : π / 2 < 2 * π / 3 := by linarith [pi_pos]
  obtain ⟨hf, hg⟩ := gerver_signs le_rfl hθ₁ hG
  obtain ⟨hφ, hφψ, hψ, hJ, hM⟩ := hG
  have hspec : FivePhaseSpec (π / 2) φ ψ lam := by
    refine ⟨hφ, hφψ, hψ, ?_, ?_, hJ, hM⟩
    · rw [fivePhaseArm_of_le le_rfl]; exact hf.le
    · rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl, hJ]; exact hg.le
  have hS := (gerverFormula_spec_iff _ _ _ _).mp (Bridge.abφθSpec_of_fivePhaseSpec hspec)
  obtain ⟨h1, h2⟩ := Sofa.GC.Spec_mem_target hS
  simp only [Sofa.IA.Iv.Mem, Sofa.GC.target, Sofa.GC.cφ₀, Sofa.GC.cθ₀, Sofa.GC.rad,
    Sofa.IA.S] at h1 h2
  norm_num at h1 h2
  have := θ₂_ge
  have := pi_lt_d2
  linarith [h1.1, h2.1]

/-- Obtuse-order roots have `L < θ/2 < θ₂/2`. -/
theorem length_lt_of_obtuse {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (h : ObtuseTypeRoot θ φ ψ lam) : θ - ψ - φ < θ₂ / 2 := by
  obtain ⟨hφ, h1, -, -⟩ := h
  linarith [hθ.2]

/-- **No Gerver root on `L = H_max`** (Section 16.4.3, "Counting the solutions": along the
Gerver branch `dL/d𝗄 < 0` while `L < H_max`, by the moving-cut comparison of Lemma 16.3.1, second
statement, so "the branch can never leave this range"). -/
def GerverLengthGap : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam : ℝ, GerverTypeRoot θ φ ψ lam → θ - ψ - φ ≠ θ₂ / 2

/-- **`GerverLengthBound` by continuation from the right angle** (Section 16.4.3): from the
implicit function theorem at every root (`LocalBranch`), compactness (`RootsClosed`) and the gap
`GerverLengthGap`. -/
theorem gerverLengthBound_of (hB : LocalBranch) (hC : RootsClosed) (hgap : GerverLengthGap) :
    GerverLengthBound := by
  set I := Ico (π / 2) θ₂ with hI
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ico
  set f : I → Prop := fun x =>
    ∃ c : ℝ × ℝ × ℝ, obtuseTriple x c ∧ θ₂ / 2 < x.1 - c.2.1 - c.1 with hf
  have hstrict : ∀ θ ∈ I, ∀ c : ℝ × ℝ × ℝ, obtuseTriple θ c → θ₂ / 2 ≤ θ - c.2.1 - c.1 →
      θ₂ / 2 < θ - c.2.1 - c.1 := by
    intro θ hθ c hc hle
    rcases hc with hG | hO
    · exact lt_of_le_of_ne hle (Ne.symm (hgap θ hθ _ _ _ hG))
    · have := length_lt_of_obtuse hθ hO
      linarith
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rw [nhds_subtype_eq_comap, Filter.eventually_comap]
    by_cases hx : f x
    · obtain ⟨c₀, h₀, hL₀⟩ := hx
      set ε := (x.1 - c₀.2.1 - c₀.1 - θ₂ / 2) / 4 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      obtain ⟨r, -, -, hex⟩ := hB x.1 x.2 c₀ h₀
      have hnear : ∀ᶠ θ in 𝓝 x.1, |θ - x.1| < ε := by
        filter_upwards [Metric.ball_mem_nhds x.1 hε0] with θ hθ
        rwa [Metric.mem_ball, Real.dist_eq] at hθ
      filter_upwards [hex ε hε0, hnear] with θ he hn y hy
      subst hy
      refine propext ⟨fun _ => ⟨c₀, h₀, hL₀⟩, fun _ => ?_⟩
      obtain ⟨c, hc, hcd⟩ := he y.2
      refine ⟨c, hc, ?_⟩
      have hd1 : dist c.1 c₀.1 ≤ dist c c₀ := by
        rw [Prod.dist_eq]; exact le_max_left _ _
      have hd2 : dist c.2.1 c₀.2.1 ≤ dist c c₀ := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      rw [Real.dist_eq] at hd1 hd2
      have a1 := abs_lt.mp (lt_of_le_of_lt hd1 hcd)
      have a2 := abs_lt.mp (lt_of_le_of_lt hd2 hcd)
      have a3 := abs_lt.mp hn
      linarith [a1.1, a2.1, a3.1]
    · have hall : ∀ c : ℝ × ℝ × ℝ, obtuseTriple x.1 c → x.1 - c.2.1 - c.1 < θ₂ / 2 := by
        intro c hc
        by_contra hn
        exact hx ⟨c, hc, hstrict x.1 x.2 c hc (not_lt.mp hn)⟩
      set R : Set (ℝ × (ℝ × ℝ × ℝ)) := {p | p.1 ∈ Ico (π / 2) θ₂ ∧ obtuseTriple p.1 p.2}
        with hR
      have hcl : IsClosed {p : ℝ × (ℝ × ℝ × ℝ) | θ₂ / 2 ≤ p.1 - p.2.2.1 - p.2.1} :=
        isClosed_le continuous_const (by fun_prop)
      set T : Set (ℝ × (ℝ × ℝ × ℝ)) := closure R ∩ ((Icc (π / 2) θ₂ ×ˢ rootBox) ∩
        {p : ℝ × (ℝ × ℝ × ℝ) | θ₂ / 2 ≤ p.1 - p.2.2.1 - p.2.1}) with hT
      have hTc : IsCompact T :=
        ((isCompact_Icc.prod isCompact_rootBox).inter_right hcl).inter_left isClosed_closure
      have hP : IsClosed (Prod.fst '' T) := (hTc.image continuous_fst).isClosed
      have hxP : x.1 ∉ Prod.fst '' T := by
        rintro ⟨⟨θ, c⟩, ⟨hcl', -, hLe⟩, e⟩
        simp only at e
        subst e
        have := hall c (hC x.1 x.2 c hcl')
        have hLe' : θ₂ / 2 ≤ x.1 - c.2.1 - c.1 := hLe
        linarith
      filter_upwards [hP.isOpen_compl.mem_nhds hxP] with θ hθ y hy
      subst hy
      refine propext ⟨fun ⟨c, hc, hL⟩ => absurd ?_ hθ, fun h => absurd h hx⟩
      exact ⟨(y.1, c), ⟨subset_closure ⟨y.2, hc⟩,
        ⟨⟨y.2.1, y.2.2.le⟩, root_mem_rootBox y.2 hc⟩, hL.le⟩, rfl⟩
  have hf0 : ¬ f ⟨π / 2, pi_div_two_mem⟩ := by
    rintro ⟨c, hc, hL⟩
    rcases hc with hG | hO
    · have := length_right_gerver hG
      linarith
    · have := length_lt_of_obtuse pi_div_two_mem hO
      linarith
  intro θ hθ φ ψ lam hG
  by_contra hn
  apply hf0
  rw [hlc.apply_eq_of_preconnectedSpace ⟨π / 2, pi_div_two_mem⟩ ⟨θ, hθ⟩]
  exact ⟨(φ, ψ, lam), Or.inl hG, not_le.mp hn⟩

/-- **`FiveBoundsMainAll`** (Lemma 16.1.2 at every root) from `LocalBranch`, `RootsClosed` and
`GerverLengthGap`. -/
theorem fiveBoundsMainAll_of_gap (hB : LocalBranch) (hC : RootsClosed)
    (hgap : GerverLengthGap) : FiveBoundsMainAll :=
  fiveBoundsMainAll_of_length (gerverLengthBound_of hB hC hgap)

end FiveSofa

end AngledSofa
