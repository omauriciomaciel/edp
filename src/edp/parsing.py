"""LaTeX -> SymPy: lê a EDP a u_x + b u_y = c e a curva inicial."""
from sympy import Function, Symbol, expand, pi, symbols
from sympy.parsing.latex import parse_latex

x, y, s, t = symbols('x y s t')
U = Symbol('u')
u_x, u_y = Symbol('u_{x}'), Symbol('u_{y}')
F = Function('F')


def le(latex):
    """parse_latex que entende \\pi como a constante π (o parser devolve um símbolo pi)."""
    return parse_latex(latex).subs(Symbol('pi'), pi)


def coeficientes(latex_eq):
    """Devolve (a, b, c) de a u_x + b u_y = c, com a, b, c funções de (x, y, u).

    Constantes (a, b, m...) viram símbolos com nonzero=True, o que evita o
    Piecewise do caso degenerado nas integrais.
    """
    edp = le(latex_eq).doit()  # doit avalia somas aninhadas que o parser deixa cruas
    edp = edp.subs({k: Symbol(k.name, nonzero=True) for k in edp.free_symbols - {x, y, U, u_x, u_y}})
    lhs = expand(edp.lhs)
    a, b = lhs.coeff(u_x), lhs.coeff(u_y)
    c = edp.rhs - (lhs - a*u_x - b*u_y)  # termos sem derivada (ex.: u, u^2) vão para a direita
    if any(e.has(u_x, u_y) for e in (a, b, c)):
        raise NotImplementedError(f'não é quasilinear: {edp}')
    return a, b, c


def curva_inicial(ics, a=0):
    """Devolve ((x0(s), y0(s)), h(s)) com u(x0, y0) = h.

    ics: LaTeX, ex. r'u(s,0)=2s'. Sem ics, u = F(s) na curva x=0 (ou y=0 se a=0),
    com F arbitrária.
    """
    if ics:
        cond = le(ics)
        return tuple(cond.lhs.args), cond.rhs
    return ((s, 0) if a == 0 else (0, s)), F(s)
