module

public import EDP.Onda.DAlembert
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Ex03 - Corda com velocidade inicial

Resolução: `notebooks/02_onda/01_dalembert.ipynb`, Ex03.

`f = 0`, `g = cos x`, `c = 1`: o notebook acha `cos x sin t`. Ela é a fórmula
de d'Alembert com `f = 0` e `G = sin`, uma primitiva de `g = cos`.
-/

open Real

public section

namespace EDP.Onda

theorem ex03_forma (x t : ℝ) : cos x * sin t = dalembert (fun _ => 0) sin 1 x t := by
  simp only [dalembert, one_mul, Real.sin_add, Real.sin_sub]
  ring

theorem ex03_onda (x t : ℝ) :
    deriv (fun t => deriv (fun t => cos x * sin t) t) t
      = 1 ^ 2 * deriv (fun x => deriv (fun x => cos x * sin t) x) x := by
  simp only [ex03_forma]
  exact dalembert_onda (fun _ => 0) sin (differentiable_const 0)
    (by rw [deriv_const']; exact differentiable_const 0) differentiable_sin
    (by rw [Real.deriv_sin]; exact differentiable_cos) 1 x t

theorem ex03_inicial (x : ℝ) : cos x * sin 0 = 0 := by
  simp

theorem ex03_velocidade (x : ℝ) : deriv (fun t => cos x * sin t) 0 = cos x := by
  simp only [ex03_forma]
  exact (dalembert_velocidade (fun _ => 0) sin (differentiable_const 0) differentiable_sin
    (one_ne_zero : (1 : ℝ) ≠ 0) x).trans (by simp)

end EDP.Onda
