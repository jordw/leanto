from genpy.tests.fixtures.small.fixtures.option_lists import gather, leaf, shown, wrap


def main() -> None:
    t = gather((leaf(2), None, leaf(3)))
    for x in (t, wrap(t), wrap(wrap(leaf(7)))):
        print(shown(x))


if __name__ == "__main__":
    main()
