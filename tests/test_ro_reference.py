from __future__ import annotations

import sys
import unittest
from pathlib import Path


BACKENDS = Path(__file__).resolve().parents[1] / "backends"
sys.path.insert(0, str(BACKENDS))

from ro_reference import (  # noqa: E402
    CausalityError,
    LazyRandomOracleSemantics,
    Literal,
    RandomOracleDecl,
    RandomOracleError,
    RandomOracleTypeError,
    RandomOracleValue,
    Sort,
    Symbol,
    TupleTerm,
    UnsupportedRandomOracle,
)


class LazyRandomOracleSemanticsTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tag = Symbol("tag", Sort.MESSAGE)
        self.other_tag = Symbol("other_tag", Sort.MESSAGE)
        self.model = LazyRandomOracleSemantics(
            [RandomOracleDecl("H", (Sort.MESSAGE,), Sort.G2)]
        )

    def test_repeated_query_reuses_the_same_value(self) -> None:
        first = self.model.query("H", [self.tag])
        second = self.model.query("H", [self.tag])

        self.assertIs(first, second)
        self.assertTrue(self.model.events[0].fresh)
        self.assertFalse(self.model.events[1].fresh)
        self.assertEqual(1, len(self.model.table("H")))

    def test_distinct_keys_receive_independent_symbols(self) -> None:
        first = self.model.query("H", [self.tag])
        second = self.model.query("H", [self.other_tag])

        self.assertNotEqual(first, second)
        self.assertNotEqual(first.serial, second.serial)
        self.assertEqual(2, len(self.model.table("H")))

    def test_internal_and_direct_calls_share_one_table(self) -> None:
        internal = self.model.query("H", [self.tag], caller="key_oracle")
        direct = self.model.query("H", [self.tag], caller="adversary")

        self.assertIs(internal, direct)
        self.assertEqual(["key_oracle", "adversary"], [e.caller for e in self.model.events])

    def test_oracle_name_is_part_of_the_table_namespace(self) -> None:
        model = LazyRandomOracleSemantics(
            [
                RandomOracleDecl("H", (Sort.MESSAGE,), Sort.G2),
                RandomOracleDecl("J", (Sort.MESSAGE,), Sort.G2),
            ]
        )

        self.assertNotEqual(model.query("H", [self.tag]), model.query("J", [self.tag]))

    def test_type_mismatch_is_rejected(self) -> None:
        with self.assertRaises(RandomOracleTypeError):
            self.model.query("H", [Symbol("x", Sort.FP)])

    def test_duplicate_oracle_names_are_rejected(self) -> None:
        declaration = RandomOracleDecl("H", (Sort.MESSAGE,), Sort.G2)
        with self.assertRaises(RandomOracleError):
            LazyRandomOracleSemantics([declaration, declaration])

    def test_hash_to_field_is_not_silently_accepted(self) -> None:
        with self.assertRaises(UnsupportedRandomOracle):
            RandomOracleDecl("Hf", (Sort.G1,), Sort.FP)

    def test_unissued_ro_value_cannot_be_used_as_an_earlier_key(self) -> None:
        model = LazyRandomOracleSemantics(
            [RandomOracleDecl("J", (Sort.G2,), Sort.G1)]
        )
        future = RandomOracleValue("H", 99, Sort.G2)

        with self.assertRaises(CausalityError):
            model.query("J", [future])

    def test_an_issued_value_may_feed_a_later_query(self) -> None:
        model = LazyRandomOracleSemantics(
            [
                RandomOracleDecl("H", (Sort.MESSAGE,), Sort.G2),
                RandomOracleDecl("J", (Sort.G2,), Sort.G1),
            ]
        )
        h_value = model.query("H", [self.tag])

        j_value = model.query("J", [h_value])

        self.assertEqual(Sort.G1, j_value.sort)
        self.assertEqual(2, len(model.events))

    def test_causality_is_checked_inside_encoded_tuple_keys(self) -> None:
        model = LazyRandomOracleSemantics(
            [RandomOracleDecl("H", (Sort.MESSAGE,), Sort.G2)]
        )
        future = RandomOracleValue("J", 7, Sort.G1)
        encoded = TupleTerm((Literal("tag", Sort.MESSAGE), future))

        with self.assertRaises(CausalityError):
            model.query("H", [encoded])


if __name__ == "__main__":
    unittest.main()
