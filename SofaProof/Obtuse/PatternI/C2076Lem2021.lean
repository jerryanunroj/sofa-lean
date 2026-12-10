import SofaProof.Obtuse.PatternI.C2076Lem2021Al
import SofaProof.Obtuse.PatternI.C2077Refl

/-!
# Lemma 20.2.1 (first variation)

"Let `K` satisfy (20.4) and `t ∈ Θ_n`. Then `σ^exp ≤ H¹(U_t) + εδ`. If `q_K(t) · e₂ < 0`, then
`σ^exp ≤ εδ`. The mirror statements hold for the sides with normals `β(t)` and the rays
`q_K(t) + λ v_β(t)`."

The statements for the normals `α(t)` are `L2021.al_main` (`C2076Lem2021Al.lean`). The printed
proof ends with "Reflection gives the other family". We apply `al_main` to the reflection
`M K`, `M = (x, y) ↦ (−x, y)`, at the time `θ − t`. The reflection carries `e_K(β(t))` to
`e_{M K}(α(θ − t))`, `N_n(K)` to `N_n(M K)`, `q_K(t) + λ v_β(t)` to `q_{M K}(θ − t) − λ v_α(θ − t)`,
`W_K(w)` to `W_{M K}(θ − w)`, and preserves heights.

## Main statements

* `L2021.be_main`: Lemma 20.2.1 for the sides with normals `β(t)`.
* `lem2021 : Lem2021`: **Lemma 20.2.1**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace L2021

open R2077

variable {θ : ℝ} {n : ℕ} {K : Set ℝ²} {t : ℝ}

local notation "M" => Sofa.mirror (π / 2)

theorem M_v (ψ : ℝ) : M (v ψ) = -v (π - ψ) := by
  refine ext_two ?_ ?_
  · rw [M_zero]; simp [v_coord_zero, sin_pi_sub]
  · rw [M_one]; simp [v_coord_one, cos_pi_sub]

theorem isometry_M : Isometry (M) := by
  rw [← coe_mirrorL]; exact (mirrorL (π / 2)).isometry

/-- `q_{M K}(θ − t) = M q_K(t)`. -/
theorem innerC_mirror (h0 : π / 2 < θ) (hπ : θ < π) (K : Set ℝ²) (t : ℝ) :
    innerC θ (M '' K) (θ - t) = M (innerC θ K t) := by
  have hs : sin θ ≠ 0 := (sin_pos' h0 hπ).ne'
  have hc := one_add_cos_ne h0 hπ
  refine eq_of_inner_u_al_u_be (t := θ - t) hs ?_ ?_
  · rw [inner_innerC_u_al hs hc, inner_M_u, supportFn_M, pi_sub_al, sub_sub_cancel,
      inner_innerC_u_be hs hc]
  · rw [inner_innerC_u_be hs hc, inner_M_u, supportFn_M, pi_sub_be, sub_sub_cancel,
      inner_innerC_u_al hs hc]

theorem expLenN_mirror (θ : ℝ) (n : ℕ) (K : Set ℝ²) (ψ : ℝ) :
    expLenN θ n (M '' K) {ψ} = expLenN θ n K {π - ψ} := by
  have hpre : ∀ (A : Set ℝ²) (φ : ℝ), normPre A {φ} = edge A φ := fun A φ => by
    simp [normPre]
  have hcl : closure (M '' nicheN θ n K) = M '' closure (nicheN θ n K) := by
    rw [← coe_mirrorL]
    exact ((mirrorL (π / 2)).toHomeomorph.image_closure _).symm
  rw [expLenN, expLenN, hpre, hpre, edge_mirror, nicheN_mirror, hcl, ← image_sdiff M_injective,
    isometry_M.hausdorffMeasure_image (Or.inl zero_le_one)]
  congr 3
  ring

/-- The parameter set `U_t` of the ray `q_K(t) + λ v_β(t)`. -/
def UsetB (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : Set ℝ :=
  {l | 0 ≤ l ∧ ∀ w ∈ meshO θ n, (w = t - θ / n ∨ w = t + θ / n) →
    innerC θ K t + l • v (be t) ∉ wedgeS θ K w}

theorem Uset_mirror (h0 : π / 2 < θ) (hπ : θ < π) (K : Set ℝ²) (t : ℝ) :
    Uset θ n (M '' K) (θ - t) = UsetB θ n K t := by
  have hpt : ∀ l : ℝ, innerC θ (M '' K) (θ - t) - l • v (al θ (θ - t)) =
      M (innerC θ K t + l • v (be t)) := by
    intro l
    rw [mirror_add, mirror_smul, M_v, innerC_mirror h0 hπ, pi_sub_be, smul_neg, sub_eq_add_neg]
  have hw : ∀ (p : ℝ²) (w : ℝ), M p ∈ wedgeS θ (M '' K) w ↔ p ∈ wedgeS θ K (θ - w) := by
    intro p w
    rw [wedgeS_mirror, mem_mirror_image, mirror_mirror]
  ext l
  simp only [Uset, UsetB, mem_ofPred_eq, hpt, hw]
  refine and_congr_right fun _ => ⟨fun h w hw' hnb => ?_, fun h w hw' hnb => ?_⟩
  · have := h (θ - w) (mesh_symm hw') (by rcases hnb with rfl | rfl <;> [right; left] <;> ring)
    rwa [sub_sub_cancel] at this
  · exact h (θ - w) (mesh_symm hw') (by rcases hnb with rfl | rfl <;> [right; left] <;> ring)

theorem cornerH_mirror (h0 : π / 2 < θ) (hπ : θ < π) (K : Set ℝ²) (t : ℝ) :
    cornerH θ (M '' K) (θ - t) = cornerH θ K t := by
  rw [cornerH, cornerH, innerC_mirror h0 hπ, M_one]

/-- **Lemma 20.2.1** for the sides with normals `β(t)` and the rays `q_K(t) + λ v_β(t)`. -/
theorem be_main {ε : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) (hn : 2 ≤ n) (hK : IsPolyCapO θ n K)
    (hε : 0 ≤ ε) (hFV : FirstVar204 θ n ε K) (ht : t ∈ meshO θ n) :
    expLenN θ n K {be t} ≤ volume (UsetB θ n K t) + ENNReal.ofReal (ε * (θ / n)) ∧
      (cornerH θ K t < 0 → expLenN θ n K {be t} ≤ ENNReal.ofReal (ε * (θ / n))) := by
  have h := al_main h0 hπ hn (isPolyCapO_mirror hK) hε (firstVar204_mirror hFV) (mesh_symm ht)
  rw [expLenN_mirror, pi_sub_al, sub_sub_cancel, Uset_mirror h0 hπ, cornerH_mirror h0 hπ] at h
  exact h

end L2021

open L2021 in
/-- **Lemma 20.2.1** (first variation): "Let `K` satisfy (20.4) and `t ∈ Θ_n`. Then
`σ^exp ≤ H¹(U_t) + εδ`. If `q_K(t) · e₂ < 0`, then `σ^exp ≤ εδ`. The mirror statements hold
for the sides with normals `β(t)` and the rays `q_K(t) + λ v_β(t)`." -/
theorem lem2021 : Lem2021 := by
  intro θ h0 h1 k ε K hK hε hFV t ht
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hn : 2 ≤ 2 ^ (k + 2) :=
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : ((2 ^ (k + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 2) := by push_cast; ring
  have ha := al_main h0 hπ hn hK hε hFV ht
  have hb := be_main h0 hπ hn hK hε hFV ht
  simp only [Uset, UsetB, hcast] at ha hb
  exact ⟨ha, hb⟩

end AngledSofa.Obtuse.PatternI.C2076
