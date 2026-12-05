import Fixtures.PyClash.HTTPUtil
import Fixtures.PyClash.HttpUtil
/-! Two modules whose Python files would be one (`http_util.py`): `leanto gen
--to py` must reject them with an error naming both (audit/py F11; bin/test,
expected output in tests/errors/PyClash.txt), not write one over the other. -/
