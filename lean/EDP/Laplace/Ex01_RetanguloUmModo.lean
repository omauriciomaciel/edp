module

public import EDP.Laplace.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex01 - Retângulo com um modo

Resolução: `notebooks/04_laplace/01_separacao_variaveis.ipynb`, Ex01.

`Δu = 0` em `[0, 1]²`, `u(x, 1) = sin πx` e `u = 0` nos outros lados. A solução é a
série do retângulo com `a_n = nπ` e só `c_1 = 1/sinh π`, que fica igual à forma do
notebook, `sin(πx) sinh(πy)/sinh π`.
-/

open Real

public section

namespace EDP.Laplace

/-- Só o modo 1, dividido por `sinh π` para valer `sin πx` em `y = 1`. -/
noncomputable def ex01c (n : ℕ) : ℝ := if n = 1 then 1 / sinh π else 0

theorem ex01_forma (x y : ℝ) :
    retangulo (fun n => n * π) ex01c 2 x y = sin (π * x) * sinh (π * y) / sinh π := by
  simp [retangulo, ex01c, Finset.sum_range_succ]
  ring

theorem ex01_laplace (x y : ℝ) :
    deriv (fun x => deriv (fun x => retangulo (fun n => n * π) ex01c 2 x y) x) x
      + deriv (fun y => deriv (fun y => retangulo (fun n => n * π) ex01c 2 x y) y) y = 0 :=
  retangulo_laplace _ ex01c 2 x y

theorem ex01_esquerda (y : ℝ) : retangulo (fun n => n * π) ex01c 2 0 y = 0 :=
  retangulo_esquerda _ ex01c 2 y

theorem ex01_direita (y : ℝ) : retangulo (fun n => n * π) ex01c 2 1 y = 0 :=
  retangulo_direita (fun n => n * π) ex01c 2 (L := 1) (fun _ => mul_one _) y

theorem ex01_base (x : ℝ) : retangulo (fun n => n * π) ex01c 2 x 0 = 0 :=
  retangulo_base _ ex01c 2 x

theorem ex01_topo (x : ℝ) : retangulo (fun n => n * π) ex01c 2 x 1 = sin (π * x) := by
  rw [ex01_forma, mul_one, mul_div_assoc, div_self (Real.sinh_pos_iff.mpr pi_pos).ne', mul_one]

end EDP.Laplace
