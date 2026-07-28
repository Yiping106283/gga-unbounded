"""Bounded symbolic reference semantics for random oracles.

This module deliberately does not try to prove an unbounded security game.  It
defines the small-step lazy-sampling behavior that the OCaml lowering must
preserve.  Each new, normalized input receives a fresh symbolic output; a
repeated input receives the exact same output, independently of which caller
made the query.

The first supported fragment only permits hash-to-group random oracles.  A
hash-to-field result needs a separate public-random-scalar representation in
the unbounded knowledge engine and is therefore rejected here for now.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Callable, Iterable, Mapping, Sequence, Tuple, Union


class Sort(str, Enum):
    MESSAGE = "Msg"
    FP = "Fp"
    G1 = "G1"
    G2 = "G2"
    GT = "GT"


GROUP_SORTS = frozenset({Sort.G1, Sort.G2, Sort.GT})


@dataclass(frozen=True)
class Symbol:
    """A symbolic value supplied by setup, the adversary, or an oracle."""

    name: str
    sort: Sort


@dataclass(frozen=True)
class Literal:
    """A public literal with an explicit sort."""

    value: Union[str, int]
    sort: Sort


@dataclass(frozen=True)
class TupleTerm:
    """A typed encoding of several values into one message-domain value."""

    items: Tuple["Term", ...]
    sort: Sort = Sort.MESSAGE


@dataclass(frozen=True)
class RandomOracleDecl:
    name: str
    domain: Tuple[Sort, ...]
    codomain: Sort

    def __post_init__(self) -> None:
        if not self.name:
            raise ValueError("random-oracle name must not be empty")
        if not self.domain:
            raise ValueError(f"random oracle {self.name} needs a non-empty domain")
        if self.codomain not in GROUP_SORTS:
            raise UnsupportedRandomOracle(
                f"{self.name}: codomain {self.codomain.value} is outside the "
                "hash-to-group-v1 fragment"
            )


@dataclass(frozen=True)
class RandomOracleValue:
    """A fresh symbolic value assigned to one normalized RO key."""

    oracle: str
    serial: int
    sort: Sort


Term = Union[Symbol, Literal, TupleTerm, RandomOracleValue]
Key = Tuple[Term, ...]
Normalizer = Callable[[Term], Term]


@dataclass(frozen=True)
class QueryEvent:
    step: int
    caller: str
    oracle: str
    key: Key
    value: RandomOracleValue
    fresh: bool


class RandomOracleError(ValueError):
    pass


class UnsupportedRandomOracle(RandomOracleError):
    pass


class UnknownRandomOracle(RandomOracleError):
    pass


class RandomOracleTypeError(RandomOracleError):
    pass


class CausalityError(RandomOracleError):
    pass


def identity_normalizer(term: Term) -> Term:
    return term


class LazyRandomOracleSemantics:
    """Execute a bounded transcript using symbolic lazy sampling.

    The table key is ``(oracle name, normalized arguments)``.  The caller is
    recorded in the transcript but intentionally excluded from the key: a
    protocol-internal call and a direct adversarial call must see one shared
    random function.
    """

    def __init__(
        self,
        declarations: Iterable[RandomOracleDecl],
        *,
        normalizers: Mapping[Sort, Normalizer] | None = None,
    ) -> None:
        decls = tuple(declarations)
        names = [decl.name for decl in decls]
        if len(names) != len(set(names)):
            raise RandomOracleError("random-oracle names must be unique")

        self._declarations = {decl.name: decl for decl in decls}
        self._normalizers = dict(normalizers or {})
        self._tables: dict[str, dict[Key, RandomOracleValue]] = {
            decl.name: {} for decl in decls
        }
        self._issued: set[RandomOracleValue] = set()
        self._events: list[QueryEvent] = []
        self._next_serial = 0

    @property
    def events(self) -> Tuple[QueryEvent, ...]:
        return tuple(self._events)

    def table(self, oracle: str) -> Mapping[Key, RandomOracleValue]:
        self._declaration(oracle)
        return dict(self._tables[oracle])

    def query(
        self,
        oracle: str,
        arguments: Sequence[Term],
        *,
        caller: str = "adversary",
    ) -> RandomOracleValue:
        decl = self._declaration(oracle)
        if len(arguments) != len(decl.domain):
            raise RandomOracleTypeError(
                f"{oracle}: expected {len(decl.domain)} arguments, got "
                f"{len(arguments)}"
            )

        normalized = tuple(
            self._normalize(expected, argument)
            for expected, argument in zip(decl.domain, arguments)
        )
        for argument in normalized:
            self._ensure_causal(argument)

        table = self._tables[oracle]
        value = table.get(normalized)
        fresh = value is None
        if value is None:
            value = RandomOracleValue(
                oracle=oracle,
                serial=self._next_serial,
                sort=decl.codomain,
            )
            self._next_serial += 1
            table[normalized] = value
            self._issued.add(value)

        self._events.append(
            QueryEvent(
                step=len(self._events),
                caller=caller,
                oracle=oracle,
                key=normalized,
                value=value,
                fresh=fresh,
            )
        )
        return value

    def _declaration(self, oracle: str) -> RandomOracleDecl:
        try:
            return self._declarations[oracle]
        except KeyError as exc:
            raise UnknownRandomOracle(oracle) from exc

    def _normalize(self, expected: Sort, argument: Term) -> Term:
        if argument.sort != expected:
            raise RandomOracleTypeError(
                f"expected {expected.value}, got {argument.sort.value}"
            )
        normalizer = self._normalizers.get(expected, identity_normalizer)
        normalized = normalizer(argument)
        if normalized.sort != expected:
            raise RandomOracleTypeError(
                f"normalizer changed {expected.value} into {normalized.sort.value}"
            )
        return normalized

    def _ensure_causal(self, term: Term) -> None:
        if isinstance(term, RandomOracleValue):
            if term not in self._issued:
                raise CausalityError(
                    f"RO value {term.oracle}#{term.serial} was used before it was issued"
                )
            return
        if isinstance(term, TupleTerm):
            for item in term.items:
                self._ensure_causal(item)
