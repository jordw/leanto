from genpy.tests.fixtures.small.fixtures.models.g.api import twice_score
from genpy.tests.fixtures.small.fixtures.models.h.api import bumped_score
from genpy.tests.fixtures.small.fixtures.models.i.api import inside

for n in (0, 7, 2**70):
    for f in (twice_score, bumped_score, inside):
        print(f(n))
