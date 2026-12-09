import Fixtures.PyClash.HTTPUtil
import Fixtures.PyClash.Http_Util
/-! Two modules whose Python files would be one (`http_util.py`): `leanto gen
--to py` must reject them with an error naming both (audit/py F11; the check
is Main.lean's, for every language; bin/test, expected output in
tests/errors/PyClash.txt), not write one over the other. The second differs
by an underscore, not only by case: two files whose names differ only in
case cannot both be in this repository (macOS checkouts merge them;
Fixtures/ModuleClash.lean checks that case on module names alone). -/
