import Mathlib

/-!
# Strict decrease on a closed interval from a right limit

A function that agrees on `(a, b]` with a strictly decreasing function `f`, and whose value at
`a` is the right limit of `f` at `a`, is strictly decreasing on `[a, b]`. This glues the obtuse
five-phase branch of Corollary 22.2.1 to the value at `π/2`.
-/

namespace AngledSofa.Monotonicity

open Set Filter Topology

theorem strictAntiOn_Icc_of_right_limit {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {f g : ℝ → α} {a b : ℝ} (hf : StrictAntiOn f (Ioc a b))
    (hgf : ∀ x ∈ Ioc a b, g x = f x) (hL : Tendsto f (𝓝[>] a) (𝓝 (g a))) :
    StrictAntiOn g (Icc a b) := by
  intro x hx y hy hxy
  have hyI : y ∈ Ioc a b := ⟨hx.1.trans_lt hxy, hy.2⟩
  rcases hx.1.eq_or_lt with rfl | hxa
  · set m := (a + y) / 2
    have hm : m ∈ Ioc a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith [hy.2]⟩
    have hmy : m < y := by simp only [m]; linarith
    have h1 : g y < f m := by rw [hgf y hyI]; exact hf hm hyI hmy
    have h2 : f m ≤ g a := by
      refine ge_of_tendsto hL ?_
      filter_upwards [Ioo_mem_nhdsGT hm.1] with z hz
      exact (hf ⟨hz.1, hz.2.le.trans hm.2⟩ hm hz.2).le
    exact h1.trans_le h2
  · rw [hgf x ⟨hxa, hx.2⟩, hgf y hyI]
    exact hf ⟨hxa, hx.2⟩ hyI hxy

end AngledSofa.Monotonicity
