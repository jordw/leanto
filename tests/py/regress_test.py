"""Regressions found by the VERINA corpus and by code reviews
(Fixtures/Regress.lean): what a host sees beyond the results, which
Fixtures/Replay/Regress.lean checks in every language (replay_test.py)."""

import pytest

from gen.fixtures import regress as R


def test_bang_accessors_print_leans_panic_message(capsys: pytest.CaptureFixture[str]) -> None:
    R.bang_list((1, 2), 5)
    R.bang_arr((1, 2), 5)
    R.erase_bang((1, 2), 5)
    R.set_bang((1, 2), 5)
    assert capsys.readouterr().err.splitlines() == ["PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"]
    R.bang_list((1, 2), 1)
    R.bang_arr((1, 2), 0)
    R.erase_bang((1, 2), 0)
    R.set_bang((1, 2), 1)
    assert capsys.readouterr().err == ""
