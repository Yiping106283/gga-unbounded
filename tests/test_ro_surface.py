from __future__ import annotations

import os
import subprocess
import unittest
from pathlib import Path


GGA = Path(__file__).resolve().parents[1]


class RandomOracleSurfaceTests(unittest.TestCase):
    def test_declaration_is_parsed_but_never_silently_proven(self) -> None:
        env = os.environ.copy()
        env["UBT_PATH"] = str(GGA)
        env["PATH"] = f"{GGA}{os.pathsep}{env.get('PATH', '')}"
        proc = subprocess.run(
            [str(GGA / "ubt.native"), "examples/RandomOracle/declaration-only.ubt"],
            cwd=GGA,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )

        self.assertEqual(2, proc.returncode, proc.stdout)
        self.assertIn("UNKNOWN", proc.stdout)
        self.assertIn("random oracle H requires general lazy-table lowering", proc.stdout)
        self.assertNotIn("Proven!", proc.stdout)


if __name__ == "__main__":
    unittest.main()
