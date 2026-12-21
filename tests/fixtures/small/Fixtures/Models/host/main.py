from genpy.tests.fixtures.small.fixtures.models.a.api import bumped, score
from genpy.tests.fixtures.small.fixtures.models.b.api import Decision, total


def main() -> None:
    # One Decision type, from B's API, passed into A's API.
    d = Decision(amount=7, votes=(1, 2, 3))
    print(score(d))
    print(total(d))
    print(bumped(d).amount)


if __name__ == "__main__":
    main()
