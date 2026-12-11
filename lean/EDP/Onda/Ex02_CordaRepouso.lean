module

public import EDP.Onda.DAlembert
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Ex02 - Corda partindo do repouso

Resolução: `notebooks/02_onda/01_dalembert.ipynb`, Ex02.

`f = sin x`, `g = 0`, `c = 2`: o notebook acha a onda estacionária `sin x cos 2t`.
Ela é a fórmula de d'Alembert com `f = sin` e `G = 0`, então herda a EDP e as
condições iniciais.
-/

open Real

public section

namespace EDP.Onda

theorem ex02_forma (x t : ℝ) : sin x * cos (2 * t) = dalembert sin (fun _ => 0) 2 x t := by
  simp only [dalembert, Real.sin_add, Real.sin_sub]
  ring

theorem ex02_onda (x t : ℝ) :
    deriv (fun t => deriv (fun t => sin x * cos (2 * t)) t) t
      = 2 ^ 2 * deriv (fun x => deriv (fun x => sin x * cos (2 * t)) x) x := by
  simp only [ex02_forma]
  exact dalembert_onda sin (fun _ => 0) differentiable_sin
    (by rw [Real.deriv_sin]; exact differentiable_cos) (differentiable_const 0)
    (by rw [deriv_const']; exact differentiable_const 0) 2 x t

theorem ex02_inicial (x : ℝ) : sin x * cos (2 * 0) = sin x := by
  simp

theorem ex02_velocidade (x : ℝ) : deriv (fun t => sin x * cos (2 * t)) 0 = 0 := by
  simp only [ex02_forma]
  exact (dalembert_velocidade sin (fun _ => 0) differentiable_sin (differentiable_const 0)
    (two_ne_zero : (2 : ℝ) ≠ 0) x).trans (deriv_const x 0)

end EDP.Onda
