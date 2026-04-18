#!/usr/bin/env python3
"""
Drop-in replacement for groebner_basis.py using sympy instead of sage.
Provides the same JSON-based stdin/stdout protocol that ubt.native expects.
"""

import json
import sys
import ast
import traceback
from functools import reduce
from operator import mul

from sympy import symbols, QQ, groebner, Poly, factor_list, lcm, Rational, prod
from sympy.polys.orderings import grevlex


def make_ring(n):
    """Create n symbolic variables x0..x_{n-1}."""
    if n == 0:
        return []
    return symbols(' '.join(f'x{i}' for i in range(n)))


def polys_of_polylist(polylist, xs):
    """Convert JSON polylist to sympy polynomials."""
    polynomials = []
    for p in polylist:
        new_poly = Rational(0)
        for term in p:
            coeff = Rational(term[0])
            monomial = Rational(1)
            for i, exp in enumerate(term[1]):
                if exp != 0:
                    monomial *= xs[i] ** exp
            new_poly += coeff * monomial
        polynomials.append(Poly(new_poly, *xs, domain='QQ'))
    return polynomials


def polys_to_polylist(polys, xs):
    """Convert sympy polynomials back to JSON polylist format."""
    polylist = []
    for p in polys:
        poly = []
        if isinstance(p, Poly):
            p_poly = p
        else:
            p_poly = Poly(p, *xs, domain='QQ')

        terms = p_poly.terms()
        if not terms or p_poly.is_zero:
            polylist.append([[0] + [0] * len(xs)])
        else:
            for monom, coeff in terms:
                term = [int(coeff) if coeff == int(coeff) else float(coeff)]
                term.extend(list(monom))
                poly.append(term)
            polylist.append(poly)
    return polylist


def polylist_to_Ocaml(polylist):
    """Format polylist as the OCaml-expected string."""
    output = ""
    for i in range(len(polylist)):
        for j in range(len(polylist[i])):
            for k in range(len(polylist[i][j])):
                output += str(polylist[i][j][k])
                if k < len(polylist[i][j]) - 1:
                    output += ","
            if j < len(polylist[i]) - 1:
                output += "t"
        if i < len(polylist) - 1:
            output += "p"
    return output


def integer_coefficients(polys, xs):
    """Scale polynomials to have integer coefficients."""
    new_polys = []
    max_den = 1
    for p in polys:
        if isinstance(p, Poly):
            p_poly = p
        else:
            p_poly = Poly(p, *xs, domain='QQ')

        # For multivariate polys, use nth() or iterate over terms
        coeffs = []
        for monom, coeff in p_poly.terms():
            coeffs.append(coeff)
        if not coeffs:
            new_polys.append(p_poly)
            continue

        common_den = 1
        for c in coeffs:
            r = Rational(c)
            common_den = lcm(common_den, r.q)

        new_polys.append(Poly(p_poly.as_expr() * common_den, *xs, domain='QQ'))
        max_den = max(max_den, abs(int(common_den)))
    return new_polys, max_den


def interp(req):
    cmd = req['cmd']

    if cmd == "GroebnerBasis":
        polylist = req["system"]
        if polylist == []:
            return ""
        n_variables = len(polylist[0][0][1])
        if n_variables == 0:
            return ""

        xs = make_ring(n_variables)
        if n_variables == 1:
            xs = (xs,)

        polynomials = polys_of_polylist(polylist, xs)

        # Compute Gröbner basis using sympy
        poly_exprs = [p.as_expr() for p in polynomials]
        gb = groebner(poly_exprs, *xs, order='grevlex', domain='QQ')
        reduced = [Poly(g, *xs, domain='QQ') for g in gb.polys]

        # Make integer coefficients
        reduced, common_den = integer_coefficients(reduced, xs)
        reduced_polylist = polys_to_polylist(reduced, xs)

        return polylist_to_Ocaml(reduced_polylist)

    elif cmd == "reduce":
        polylist = req["system"]
        to_reduce = req["to_reduce"]
        if polylist == []:
            return ""
        n_variables = len(polylist[0][0][1])
        if n_variables == 0:
            return ""

        xs = make_ring(n_variables)
        if n_variables == 1:
            xs = (xs,)

        polynomials = polys_of_polylist(polylist, xs)
        to_reduce_poly = polys_of_polylist([to_reduce], xs)[0]

        if len(polynomials) == 0:
            reduced = to_reduce_poly
        else:
            # Reduce modulo Gröbner basis
            poly_exprs = [p.as_expr() for p in polynomials]
            gb = groebner(poly_exprs, *xs, order='grevlex', domain='QQ')
            _, reduced_expr = gb.reduce(to_reduce_poly.as_expr())
            reduced = Poly(reduced_expr, *xs, domain='QQ')

        reduced, common_den = integer_coefficients([reduced], xs)
        reduced_poly = polys_to_polylist(reduced, xs)[0]

        return polylist_to_Ocaml([reduced_poly])

    elif cmd == "Laurent":
        polylist = [req["f"], req["g"]]
        n_variables = len(polylist[0][0][1])
        n_params = req["nparams"]

        # Handle negative exponents by shifting
        for i in range(len(polylist)):
            for j in range(len(polylist[i])):
                for k in range(len(polylist[i][j][1])):
                    d = polylist[i][j][1][k]
                    if d < 0:
                        for j1 in range(len(polylist[0])):
                            polylist[0][j1][1][k] -= d
                        for j1 in range(len(polylist[1])):
                            polylist[1][j1][1][k] -= d

        xs = make_ring(n_variables)
        if n_variables == 1:
            xs = (xs,)

        polynomials = polys_of_polylist(polylist, xs)
        f = polynomials[0]
        g = polynomials[1]

        disjunction_cases = constraintsForLaurent(xs, n_params, f, g)

        disj_polylist = []
        for conj in disjunction_cases:
            conj_polys = [Poly(c, *xs, domain='QQ') if not isinstance(c, Poly) else c for c in conj]
            disj_polylist.append(polys_to_polylist(conj_polys, xs))

        output_list = []
        for conj in disj_polylist:
            output_list.append(polylist_to_Ocaml(conj))

        output = ""
        for i in range(len(output_list)):
            output += output_list[i] + "|"

        return output[:-1]

    elif cmd == "factor":
        f = req["f"]

        if f == []:
            return ""

        n_variables = len(f[0][1])
        if n_variables == 0:
            return str(f[0][0])

        xs = make_ring(n_variables)
        if n_variables == 1:
            xs = (xs,)

        # Handle negative exponents
        for j in range(len(f)):
            for k in range(len(f[j][1])):
                d = f[j][1][k]
                if d < 0:
                    for j1 in range(len(f)):
                        f[j1][1][k] -= d

        poly = polys_of_polylist([f], xs)[0]

        factors_result = factor_list(poly.as_expr(), *xs)
        # factor_list returns (content, [(factor, multiplicity), ...])
        factors = [Poly(fac, *xs, domain='QQ') for fac, _ in factors_result[1]]

        if not factors:
            factors = [poly]

        factors, common_den = integer_coefficients(factors, xs)
        factors_polylist = polys_to_polylist(factors, xs)

        return polylist_to_Ocaml(factors_polylist)

    elif cmd == "exit":
        print("end")
        sys.stdout.flush()
        sys.exit(0)


# --- Laurent polynomial support (replaces laurent_polys.py) ---

def unique(seq):
    return list(set(seq))


class ParamPoly:
    def __init__(self, xs, p_expr, n):
        self.xs = xs
        self.n_params = n
        self.old_polynomial = p_expr if isinstance(p_expr, Poly) else Poly(p_expr, *xs, domain='QQ')

    def __mul__(self, other):
        return ParamPoly(self.xs, self.old_polynomial * other.old_polynomial, self.n_params)

    def coeffs_monoms(self):
        """Split polynomial into (param_coefficient, variable_monomial) pairs."""
        poly = self.old_polynomial
        terms = poly.terms()
        output = []
        params = self.xs[:self.n_params]
        variables = self.xs[self.n_params:]

        for monom, coeff in terms:
            param_part = Rational(coeff)
            var_part = Rational(1)
            for i, exp in enumerate(monom):
                if i < self.n_params:
                    if exp != 0:
                        param_part *= self.xs[i] ** exp
                else:
                    if exp != 0:
                        var_part *= self.xs[i] ** exp
            output.append((param_part, var_part))

        # Merge terms with same variable monomial
        var_monoms = sorted(set(m for _, m in output), key=str)
        new_output = []
        for m in var_monoms:
            new_coeff = sum(c for c, vm in output if vm == m)
            new_output.append((new_coeff, m))
        return new_output

    def factorize(self):
        expr = self.old_polynomial.as_expr()
        result = factor_list(expr, *self.xs)
        factors = []
        for fac, mult in result[1]:
            for _ in range(mult):
                factors.append(ParamPoly(self.xs, fac, self.n_params))
        if not factors:
            factors = [self]
        return factors


def constraintsForLaurent(xs, n, num, den):
    """Generate disjunctive constraints for Laurent polynomial divisibility."""
    Num = ParamPoly(xs, num.as_expr(), n)
    Den = ParamPoly(xs, den.as_expr(), n)

    num_factors = Num.factorize()
    den_factors = Den.factorize()

    disjunct_cases = [[]]

    for gi in den_factors:
        new_disjunct_cases = []
        for dcase in disjunct_cases:
            gi_expr = gi.old_polynomial.as_expr()
            num_factor_exprs = [p.old_polynomial.as_expr() for p in num_factors]

            if gi_expr in num_factor_exprs:
                remaining = []
                for p in num_factors:
                    if p.old_polynomial.as_expr() != gi_expr:
                        remaining.append(p.old_polynomial)
                if remaining:
                    product = reduce(mul, [p.as_expr() for p in remaining])
                else:
                    product = Rational(1)
                new_disjunct_cases.append(dcase + [Poly(product, *xs, domain='QQ')])
                continue
            else:
                # Remainder
                try:
                    _, rem = div(Num.old_polynomial.as_expr(), gi_expr, *xs, domain='QQ')
                    new_disjunct_cases.append(dcase + [Poly(rem, *xs, domain='QQ')])
                except Exception:
                    new_disjunct_cases.append(dcase + [Num.old_polynomial])

            cm = gi.coeffs_monoms()
            if len(cm) > 1:
                for coeff, monom in cm:
                    remainder = gi.old_polynomial.as_expr() - coeff * monom
                    new_disjunct_cases.append(dcase + [Poly(remainder, *xs, domain='QQ')])

        disjunct_cases = new_disjunct_cases

    return disjunct_cases


def main():
    hashTable = {}
    try:
        while True:
            inp = sys.stdin.readline()
            if inp == '':
                break
            try:
                result = hashTable[inp]
            except Exception:
                cmd = ast.literal_eval(inp)
                result = interp(cmd)
                hashTable[inp] = result

            print(json.dumps(result))
            sys.stdout.flush()

    except Exception:
        traceback.print_exc()


if __name__ == "__main__":
    main()
