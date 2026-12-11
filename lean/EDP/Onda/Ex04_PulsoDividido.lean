module

public import EDP.Onda.DAlembert
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Ex04 - Pulso que se divide

Resolução: `notebooks/02_onda/01_dalembert.ipynb`, Ex04.

`f = e^{-x²}`, `g = 0`, `c = 1`: o notebook acha
`(e^{-(x+t)²} + e^{-(x-t)²})/2`, dois pulsos de meia altura que se afastam. Ela é a
fórmula de d'Alembert com `f = e^{-x²}` e `G = 0`.
-/

open Real

public section

namespace EDP.Onda

theorem ex04_forma (x t : ℝ) :
    (exp (-(x + t) ^ 2) + exp (-(x - t) ^ 2)) / 2 = dalembert (fun z => exp (-z ^ 2)) (fun _ => 0) 1 x t := by
  simp only [dalembert, one_mul]
  ring

theorem ex04_onda (x t : ℝ) :
    deriv (fun t => deriv (fun t => (exp (-(x + t) ^ 2) + exp (-(x - t) ^ 2)) / 2) t) t
      = 1 ^ 2 * deriv (fun x => deriv (fun x => (exp (-(x + t) ^ 2) + exp (-(x - t) ^ 2)) / 2) x) x := by
  have hd : deriv (fun z : ℝ => exp (-z ^ 2)) = fun z => exp (-z ^ 2) * -(((2 : ℕ) : ℝ) * z ^ 1) :=
    funext fun z => ((hasDerivAt_pow 2 z).neg.exp).deriv
  simp only [ex04_forma]
  exact dalembert_onda (fun z => exp (-z ^ 2)) (fun _ => 0) (by fun_prop) (by rw [hd]; fun_prop)
    (differentiable_const 0) (by rw [deriv_const']; exact differentiable_const 0) 1 x t

theorem ex04_inicial (x : ℝ) : (exp (-(x + 0) ^ 2) + exp (-(x - 0) ^ 2)) / 2 = exp (-x ^ 2) := by
  simp only [add_zero, sub_zero]
  ring

theorem ex04_velocidade (x : ℝ) :
    deriv (fun t => (exp (-(x + t) ^ 2) + exp (-(x - t) ^ 2)) / 2) 0 = 0 := by
  simp only [ex04_forma]
  exact (dalembert_velocidade (fun z => exp (-z ^ 2)) (fun _ => 0) (by fun_prop) (differentiable_const 0)
    (one_ne_zero : (1 : ℝ) ≠ 0) x).trans (deriv_const x 0)

end EDP.Onda
