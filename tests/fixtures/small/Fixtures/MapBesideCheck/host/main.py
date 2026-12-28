from genpy.tests.fixtures.small.fixtures.map_beside import Tagged, book, count, entries, no_counts, pages_in

m = count(count(no_counts(), "a", Tagged((1, 2))), "b", Tagged(()))
print(",".join(entries(m)))
print(",".join(entries(count(m, "a", Tagged((3,))))))
print(pages_in(book(("x", "yy", "x"))))
