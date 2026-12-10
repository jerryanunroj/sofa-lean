import SofaProof.Obtuse.PatternI.C2076Exp2023Seq

/-!
# Theorem 20.2.3(b): the uniform bound of the node masses

Under Lemma 20.2.1, the exposed length of every polygon side is eventually at most `M δ_i`,
for a constant `M` that does not depend on the node. This is the domination needed for the
limit in the proof of Theorem 20.2.3(b).

* At interior nodes it follows from the two-neighbor bound of (20.5).
* At the first `α`-node and the last `β`-node it follows from the one-neighbor bound and
  step E4.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {k : ℕ → ℕ} {Ks : ℕ → Set ℝ²} {εs : ℕ → ℝ}

theorem Abd_nonneg {R : ℝ} (hR : 0 ≤ R) (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) :
    0 ≤ Abd θ R := by unfold Abd; positivity

theorem lp_le_of {δ X A D s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : |X| ≤ A) (hs : 0 < s)
    (hD : s / 2 ≤ D) : (1 - cos δ - sin δ * X) / D ≤ 2 * (1 + A) / s * δ := by
  have := ell_le hδ0 hδ1 hX hs hD (-1) (Or.inr rfl)
  convert this using 2; ring

theorem lm_le_of {δ X A D s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : |X| ≤ A) (hs : 0 < s)
    (hD : s / 2 ≤ D) : (1 - cos δ + sin δ * X) / D ≤ 2 * (1 + A) / s * δ := by
  have := ell_le hδ0 hδ1 hX hs hD 1 (Or.inl rfl)
  convert this using 2; ring

namespace SeqData

variable (hS : SeqData θ K k Ks εs) (hL : Lem2021)
include hS hL

/-- **The uniform bound** for the `α`-sides (all nodes but the last). -/
theorem unifA : ∃ M, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ j, 0 < j → j + 1 < 2 ^ (k i + 2) →
    mA θ k Ks i j ≤ ENNReal.ofReal (M * dl θ k i) := by
  have hs := hS.sin_pos
  have hc := hS.one_add_cos_pos
  obtain ⟨R, hR0, -, hRev⟩ := hS.exists_radius
  have hA := Abd_nonneg hR0 hs hc
  set B := 2 * (1 + Abd θ R) / sin θ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + 2, by linarith, ?_⟩
  filter_upwards [hS.eventually_small, hRev, hS.e4A] with i ⟨e1, e2, e3, e4, e5⟩ hR hE4 j hj0 hj1
  have hδ0 := hS.dl_pos i
  have hjn : j < 2 ^ (k i + 2) := by omega
  have ht : node θ (2 ^ (k i + 2)) j ∈ meshO θ (2 ^ (k i + 2)) := node_mem hj0 hjn
  have hp : node θ (2 ^ (k i + 2)) j + θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) := by
    rw [node_pow_succ]; exact node_mem (by omega) hj1
  have hδp : 0 < sin (θ + θ / 2 ^ (k i + 2)) := lt_of_lt_of_le (half_pos hs) e2
  have he0 : 0 ≤ εs i * dl θ k i := mul_nonneg (hS.eps0 i) hδ0.le
  have he1 : εs i * dl θ k i ≤ dl θ k i := mul_le_of_le_one_left hδ0.le e5
  have hlp : lpA θ (Ks i) (node θ (2 ^ (k i + 2)) j) (dl θ k i) ≤ B * dl θ k i :=
    lp_le_of hδ0 e1 (abs_sGr_le hs hc (hS.compact i) (hS.nonempty i) hR _) hs e2
  unfold mA
  rcases Nat.lt_or_ge j 2 with hj | hj
  · -- The first node: step E4.
    have hj1' : j = 1 := by omega
    subst hj1'
    have hn1 : node θ (2 ^ (k i + 2)) 1 = dl θ k i := by rw [node_pow_eq]; simp [dl]
    have hb : bsA θ (Ks i) (node θ (2 ^ (k i + 2)) 1) (θ / 2 ^ (k i + 2)) ≤ 0 := by
      rw [hn1]; exact hE4
    refine (node_al_minus hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) ht e4 hδp hp
      hb).trans (ENNReal.ofReal_le_ofReal ?_)
    show max 0 (lpA θ (Ks i) _ (dl θ k i)) + εs i * dl θ k i ≤ (B + 2) * dl θ k i
    have : max 0 (lpA θ (Ks i) (node θ (2 ^ (k i + 2)) 1) (dl θ k i)) ≤ B * dl θ k i :=
      max_le (by positivity) hlp
    nlinarith
  · have hm : node θ (2 ^ (k i + 2)) j - θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) := by
      rw [node_pow_pred _ _ _ (by omega)]; exact node_mem (by omega) (by omega)
    have hδm : 0 < sin (θ - θ / 2 ^ (k i + 2)) := lt_of_lt_of_le (half_pos hs) e3
    have hlm : lmA θ (Ks i) (node θ (2 ^ (k i + 2)) j) (dl θ k i) ≤ B * dl θ k i :=
      lm_le_of hδ0 e1 (abs_sGl_le hs hc (hS.compact i) (hS.nonempty i) hR _) hs e3
    refine (node_al_both hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) ht e4 hδp hm hp
      hδm).trans (ENNReal.ofReal_le_ofReal ?_)
    exact nb2_le hδ0 e1 (le_max_left _ _) he0
      (max_le (by positivity) (max_le hlp hlm)) he1

/-- **The uniform bound** for the `β`-sides (all nodes but the first). -/
theorem unifB : ∃ M, 0 ≤ M ∧ ∀ᶠ i in atTop, ∀ j, 1 < j → j < 2 ^ (k i + 2) →
    mB θ k Ks i j ≤ ENNReal.ofReal (M * dl θ k i) := by
  have hs := hS.sin_pos
  have hc := hS.one_add_cos_pos
  obtain ⟨R, hR0, -, hRev⟩ := hS.exists_radius
  have hA := Abd_nonneg hR0 hs hc
  set B := 2 * (1 + Abd θ R) / sin θ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + 2, by linarith, ?_⟩
  filter_upwards [hS.eventually_small, hRev, hS.e4B] with i ⟨e1, e2, e3, e4, e5⟩ hR hE4 j hj0 hjn
  have hδ0 := hS.dl_pos i
  have ht : node θ (2 ^ (k i + 2)) j ∈ meshO θ (2 ^ (k i + 2)) := node_mem (by omega) hjn
  have hm : node θ (2 ^ (k i + 2)) j - θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) := by
    rw [node_pow_pred _ _ _ (by omega)]; exact node_mem (by omega) (by omega)
  have hδp : 0 < sin (θ + θ / 2 ^ (k i + 2)) := lt_of_lt_of_le (half_pos hs) e2
  have he0 : 0 ≤ εs i * dl θ k i := mul_nonneg (hS.eps0 i) hδ0.le
  have he1 : εs i * dl θ k i ≤ dl θ k i := mul_le_of_le_one_left hδ0.le e5
  have hlp : lpB θ (Ks i) (node θ (2 ^ (k i + 2)) j) (dl θ k i) ≤ B * dl θ k i :=
    lp_le_of hδ0 e1 (abs_sFl_le hs hc (hS.compact i) (hS.nonempty i) hR _) hs e2
  unfold mB
  rcases Nat.lt_or_ge (j + 1) (2 ^ (k i + 2)) with hj | hj
  · have hp : node θ (2 ^ (k i + 2)) j + θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) := by
      rw [node_pow_succ]; exact node_mem (by omega) hj
    have hδm : 0 < sin (θ - θ / 2 ^ (k i + 2)) := lt_of_lt_of_le (half_pos hs) e3
    have hlm : lmB θ (Ks i) (node θ (2 ^ (k i + 2)) j) (dl θ k i) ≤ B * dl θ k i :=
      lm_le_of hδ0 e1 (abs_sFr_le hs hc (hS.compact i) (hS.nonempty i) hR _) hs e3
    refine (node_be_both hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) ht e4 hδp hm hp
      hδm).trans (ENNReal.ofReal_le_ofReal ?_)
    exact nb2_le hδ0 e1 (le_max_left _ _) he0
      (max_le (by positivity) (max_le hlp hlm)) he1
  · -- The last node: step E4.
    have hjl : j = 2 ^ (k i + 2) - 1 := by omega
    have hnl : node θ (2 ^ (k i + 2)) j = θ - dl θ k i := by rw [hjl, node_pow_last]; rfl
    have hb : bsB θ (Ks i) (node θ (2 ^ (k i + 2)) j) (θ / 2 ^ (k i + 2)) ≤ 0 := by
      rw [hnl]; exact hE4
    refine (node_be_minus hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) ht e4 hδp hm
      hb).trans (ENNReal.ofReal_le_ofReal ?_)
    show max 0 (lpB θ (Ks i) _ (dl θ k i)) + εs i * dl θ k i ≤ (B + 2) * dl θ k i
    have : max 0 (lpB θ (Ks i) (node θ (2 ^ (k i + 2)) j) (dl θ k i)) ≤ B * dl θ k i :=
      max_le (by positivity) hlp
    nlinarith

end SeqData

end AngledSofa.Obtuse.PatternI.C2076.E2023
