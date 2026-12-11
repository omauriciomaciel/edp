module

public import EDP.Calor.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex04 - Extremos com temperaturas diferentes

Resolução: `notebooks/03_calor/01_separacao_variaveis.ipynb`, Ex04.

`u_t = u_xx` em `[0, 1]`, `u(0) = 0`, `u(1) = 1`, `f = 0`. A solução do notebook é
o estado estacionário `x` (`α = 0`, `β = 1`) somado à série de senos de `f - x = -x`,
com `b_n = 2(-1)ⁿ/(nπ)`, truncada em 9 modos (`n < 10`; o termo `n = 0` é nulo).
-/

open Real

public section

namespace EDP.Calor

/-- Coeficientes de seno de `-x`. -/
noncomputable def ex04b (n : ℕ) : ℝ := 2 * (-1) ^ n / (n * π)

theorem ex04_calor (x t : ℝ) :
    deriv (fun t => serieSeno 1 0 1 (fun n => n * π) ex04b 10 x t) t
      = 1 * deriv (fun x => deriv (fun x => serieSeno 1 0 1 (fun n => n * π) ex04b 10 x t) x) x :=
  serieSeno_calor 1 0 1 _ ex04b 10 x t

theorem ex04_esquerda (t : ℝ) : serieSeno 1 0 1 (fun n => n * π) ex04b 10 0 t = 0 :=
  serieSeno_esquerda 1 0 1 _ ex04b 10 t

theorem ex04_direita (t : ℝ) : serieSeno 1 0 1 (fun n => n * π) ex04b 10 1 t = 1 := by
  simpa using serieSeno_direita 1 0 1 (fun n => n * π) ex04b 10 (L := 1) (fun _ => mul_one _) t

end EDP.Calor
