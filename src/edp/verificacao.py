"""Verificação por substituição: põe u na EDP e confere que sobra 0."""
from sympy import N, simplify

from .parsing import U, coeficientes, curva_inicial, s, x, y


def e_zero(expr):
    """expr == 0? Simbólico; se não fechar, numérico em pontos com x, y, s > 0
    (inversões com raiz só valem num ramo, ex. sqrt(s**2) = s exige s > 0)."""
    if simplify(expr) == 0:
        return True
    if not expr.free_symbols <= {x, y, s}:
        return False
    pts = [{x: 0.7, y: 1.3, s: 0.9}, {x: 2.1, y: 0.4, s: 1.7}, {x: 1.1, y: 2.9, s: 3.2}]
    return all(abs(N(expr.subs(p))) < 1e-9 for p in pts)


def residuo(latex_eq, u):
    """a u_x + b u_y - c com u substituída: é 0 quando u resolve a EDP."""
    a, b, c = coeficientes(latex_eq)
    return simplify((a*u.diff(x) + b*u.diff(y) - c).subs(U, u))


def verifica(latex_eq, u, ics=None):
    """True se u resolve a EDP e, com ics, também a condição inicial."""
    if not e_zero(residuo(latex_eq, u)):
        return False
    if ics:
        (x0, y0), h = curva_inicial(ics)
        return e_zero(u.subs({x: x0, y: y0}, simultaneous=True) - h)
    return True
