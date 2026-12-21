"""Properties of `leanto review --format json` output (tests/review/run.sh).

The expected English itself is in tests/review/golden (what the renderer
wrote, read by a person). Here: what must hold of any rendering.

  python tests/review/check.py <review.json> [--against <leanto check output>]
"""
import json
import re
import sys

path = sys.argv[1]
data = json.load(open(path))
specs = {s["name"]: s for s in data["specs"]}
fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)


def eng(name):
    return "\n".join(specs[name]["english"])


# every rendering has English, a Lean statement and a location
for n, s in specs.items():
    check(s["english"], f"{n}: no English")
    check(s["lean"], f"{n}: no Lean")
    check(s["spec_location"].get("line", 0) > 0, f"{n}: no spec location")
    text = eng(n)
    unread = "⟦Lean:" in text
    # the rendering status says what the English contains
    if s["rendering"] == "complete":
        check(not unread, f"{n}: complete, but the English keeps Lean")
        check(not s["fallbacks"], f"{n}: complete, but has fallbacks")
    else:
        check(unread, f"{n}: {s['rendering']}, but the English keeps no Lean")
        check(s["fallbacks"], f"{n}: {s['rendering']}, but lists no fallbacks")
    # no condition is silently dropped: every fallback's text is in the English
    for f in s["fallbacks"]:
        check(f"⟦Lean: {f}⟧" in text, f"{n}: fallback {f!r} is not in the English")
    # grouping words are balanced: parentheses open and close
    check(text.count("(") == text.count(")"), f"{n}: unbalanced parentheses")

t = data["totals"]
check(t["total"] == len(specs), "totals.total")
for k in ("complete", "partial", "unsupported"):
    check(t[k] == sum(1 for s in specs.values() if s["rendering"] == k), f"totals.{k}")

if "--vocab" in sys.argv:
    # terminology: every «…» in the English is a string an annotation supplied
    # (and nothing the renderer wrote for logic is inside one); an
    # unannotated function shows none; every use of an annotated one shows some
    src = open(sys.argv[sys.argv.index("--vocab") + 1]).read()
    supplied = set(re.findall(r'"([^"]+)"', src))
    for n, s in specs.items():
        text = eng(n)
        marked = re.findall(r"«([^»]*)»", text)
        for m in marked:
            check(m in supplied, f"{n}: «{m}» is not supplied by an annotation")
        check(bool(s["vocabulary"]) == bool(marked), f"{n}: vocabulary list and marks disagree")
    check(not specs["ReviewVocab.Spec.discountPlain"]["vocabulary"], "discountPlain has no terminology")
    check(specs["ReviewVocab.Spec.discountAtMost"]["vocabulary"] == ["discounted price"], "discountAtMost vocabulary")
    # an argument is shown once per use, labelled in order
    t = eng("ReviewVocab.Spec.discountAtMost")
    check("(«original price»: cents «cents»; «discount percentage»: percent «percent»)" in t, "labelled arguments, in order")
    # a half-labelled function labels only what it names, and still shows every argument
    t = eng("ReviewVocab.Spec.halfLabelled")
    check("(«amount»: a «cents»; b)" in t, "half-labelled arguments")
elif "--against" in sys.argv:
    # rendering covers exactly the specs the checker lists, with its status
    out = open(sys.argv[sys.argv.index("--against") + 1]).read()
    listed = {}
    for m in re.finditer(r"^(?:ok  |FAIL) (\S+): (.*?)(?: \(\S+\))?$", out, re.M):
        listed[m.group(1)] = m.group(2)
    check(listed, "leanto check listed no specs")
    check(set(listed) == set(specs), f"specs differ: {sorted(set(listed) ^ set(specs))}")
    for n, s in specs.items():
        if n in listed:
            check(listed[n] == s["proof_status_text"], f"{n}: proof status {s['proof_status_text']!r} vs check {listed[n]!r}")
else:
    # fixtures: the proof status is the existing machinery's
    check(specs["Review.Spec.provedExample"]["proof_status"] == "proved", "provedExample is proved")
    for n, s in specs.items():
        if n != "Review.Spec.provedExample":
            check(s["proof_status"] == "unproved", f"{n}: unproved expected")

    # statements that differ in Lean must read differently
    pairs = [
        ("leDir", "leReversed"), ("leDir", "geDir"), ("leDir", "ltDir"), ("ltDir", "gtDir"),
        ("geDir", "gtDir"), ("leDir", "neDir"), ("leDir", "notLe"),
        ("impLeft", "impRight"),
        ("notAnd", "andNots"), ("notOr", "orNots"), ("notAnd", "notOr"), ("andNots", "orNots"),
        ("andOrMix", "andOrMix2"), ("andThree", "orThree"),
        ("forallExists", "existsForall"), ("existsForallExists", "altThree"),
        ("boolTrue", "boolFalse"), ("boolTrue", "propNotBool"),
        ("shadowForall", "shadowExists"), ("natSub", "intSub"), ("natDiv", "intDiv"),
        ("memExists", "memForall"), ("andOrMix", "orThree"),
    ]
    for a, b in pairs:
        check(eng("Review.Spec." + a) != eng("Review.Spec." + b), f"{a} and {b} read the same")
    # statements the same in Lean read the same
    check(eng("Review.Spec.impRight") == eng("Review.Spec.impChain"), "impRight and impChain are one statement")

    def has(name, *needles):
        for w in needles:
            check(w in eng("Review.Spec." + name), f"{name}: expected {w!r} in\n{eng('Review.Spec.' + name)}")

    def lacks(name, *needles):
        for w in needles:
            check(w not in eng("Review.Spec." + name), f"{name}: {w!r} must not appear")

    # structure, not wording: what each distinction is made of
    has("leReversed", "b is at most a")
    has("geDir", "is at least"); lacks("geDir", "at most")
    has("ltDir", "less than"); has("gtDir", "greater than")
    has("natSub", "minus", "or 0 if"); lacks("natSub", " - ")
    has("natDiv", "rounded down", "0 if b is 0"); lacks("natDiv", " / ")
    has("natMod", "remainder")
    has("intSub", " - ")
    has("intDiv", "⟦Lean:")
    has("existsForall", "cannot depend"); has("forallExists", "may depend on x")
    has("shadowForall", "x₂"); check(specs["Review.Spec.shadowForall"]["notes"], "shadowForall: no note")
    has("boolTrue", "is true"); has("boolFalse", "is false")
    has("notAnd", "it is not the case that (both"); has("andNots", "both (it is not the case")
    has("impLeft", "if (if")
    has("rankOrder", "⟦Lean:"); check(specs["Review.Spec.rankOrder"]["rendering"] == "unsupported", "rankOrder unsupported")
    check(specs["Review.Spec.wholeUnread"]["rendering"] == "unsupported", "wholeUnread unsupported")
    check(specs["Review.Spec.iteInside"]["rendering"] == "partial", "iteInside partial")
    check(specs["Review.Spec.leDir"]["rendering"] == "complete", "leDir complete")

if fails:
    print("\n".join(fails), file=sys.stderr)
    sys.exit(1)
print(f"ok: {len(specs)} specs checked")
