import Mathlib

/-!
# Lipschitz bounds for continuous piecewise functions

Along the five-phase family, the arm at a fixed time `x` is `θ ↦ fivePhaseArm θ c(θ) x`. It
always equals one of four smooth phase formulas, but which formula applies changes when a
breakpoint `φ(θ)`, `θ - ψ(θ)`, `θ - φ(θ)` passes `x`. The arm is continuous across these
changes. `lipschitzOnWith_of_selection` turns this into a Lipschitz bound in `θ`: a continuous
function on an open interval that at every point equals one of finitely many `C`-Lipschitz
functions is itself `C`-Lipschitz. The proof needs no information on the switching set.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Set Filter Topology
open scoped NNReal

/-- **Continuous selections of Lipschitz functions are Lipschitz.** -/
theorem lipschitzOnWith_of_selection {ι : Type*} [Finite ι] {F : ℝ → ℝ} {P : ι → ℝ → ℝ}
    {s : Set ℝ} {C : ℝ≥0} (hso : IsOpen s) (hsc : s.OrdConnected) (hF : ContinuousOn F s)
    (hP : ∀ j, LipschitzOnWith C (P j) s) (hsel : ∀ θ ∈ s, ∃ j, F θ = P j θ) :
    LipschitzOnWith C F s := by
  -- the local bound
  have hloc : ∀ θ ∈ s, ∀ᶠ θ' in 𝓝 θ, |F θ' - F θ| ≤ C * |θ' - θ| := by
    intro θ hθ
    have hbad : ∀ j, F θ ≠ P j θ → ∀ᶠ θ' in 𝓝 θ, F θ' ≠ P j θ' := by
      intro j hj
      have hc : ContinuousAt (fun θ' => F θ' - P j θ') θ :=
        ((hF θ hθ).sub ((hP j).continuousOn θ hθ)).continuousAt (hso.mem_nhds hθ)
      have : ∀ᶠ θ' in 𝓝 θ, F θ' - P j θ' ≠ 0 :=
        hc.eventually_ne (sub_ne_zero.2 hj)
      exact this.mono fun θ' h => sub_ne_zero.1 h
    have hall : ∀ᶠ θ' in 𝓝 θ, ∀ j, F θ ≠ P j θ → F θ' ≠ P j θ' := by
      rw [eventually_all]
      intro j
      by_cases hj : F θ = P j θ
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact (hbad j hj).mono fun θ' h _ => h
    filter_upwards [hall, hso.mem_nhds hθ] with θ' h hθ'
    obtain ⟨j, hj⟩ := hsel θ' hθ'
    have hjθ : F θ = P j θ := by
      by_contra hne; exact h j hne hj
    rw [hj, hjθ]
    have := (hP j).dist_le_mul θ' hθ' θ hθ
    simpa [Real.dist_eq] using this
  -- from local to global on an interval
  have hmono : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → |F b - F a| ≤ C * (b - a) := by
    intro a ha b hb hab
    have hIcc : Icc a b ⊆ s := hsc.out ha hb
    set T := {θ | |F θ - F a| ≤ C * (θ - a)}
    have hcl : IsClosed (T ∩ Icc a b) := by
      have hc : ContinuousOn (fun θ => C * (θ - a) - |F θ - F a|) (Icc a b) :=
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
          (((hF.mono hIcc).sub continuousOn_const).abs)
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
      convert this using 1
      ext θ; simp only [T, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]
      tauto
    have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (a := a) (b := b)
      (by simp [T]) (fun x hx => by
        have hxs : x ∈ s := hIcc ⟨hx.2.1, hx.2.2.le⟩
        have h1 := hloc x hxs
        have h2 : ∀ᶠ θ' in 𝓝[>] x, |F θ' - F x| ≤ C * |θ' - x| := nhdsWithin_le_nhds h1
        filter_upwards [h2, self_mem_nhdsWithin] with θ' h3 h4
        have hx' : |F x - F a| ≤ C * (x - a) := hx.1
        rw [abs_of_pos (sub_pos.2 (show x < θ' from h4))] at h3
        show |F θ' - F a| ≤ C * (θ' - a)
        calc |F θ' - F a| ≤ |F θ' - F x| + |F x - F a| := by
              have := abs_sub_le (F θ') (F x) (F a); linarith
          _ ≤ C * (θ' - x) + C * (x - a) := add_le_add h3 hx'
          _ = C * (θ' - a) := by ring)
    exact (hsub ⟨hab, le_rfl⟩)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hmono y hy x hx h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
    exact hmono x hx y hy h

end AngledSofa.AcuteMono
