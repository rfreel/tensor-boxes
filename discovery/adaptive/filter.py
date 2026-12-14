import json
import re

D = json.load(open("/tmp/corpus"))


def match(p, s):
    return re.search(p, s, re.IGNORECASE)


def classes(s):
    lines = [
        l[11:].lower().replace(" ", "")
        for l in s.splitlines()
        if l.startswith(("%N ", "%F ", "%C "))
    ]
    rec = any(
        match(
            r"a\(n\)=[+-]?(?:\d+\*?)?a\(n-1\)(?:[+-](?:\d+\*?)?a\(n-[2-9]\))+(?:[+-]\d+)?(?:[.,]|for|with|;|$)",
            l,
        )
        and "conject" not in l
        for l in lines
    )
    for l in lines:
        if "conject" not in l or match(
            r"disprov|proof|proved|false|refut|counterexam|follows", l
        ):
            continue
        if rec or "linrec" in s:
            if match(r"mod\(?\d|divisibleby\d", l):
                yield "mod"
            if match(r"a\(n\)=.*(a\(n-1\)|\^n|fibonacci|lucas|pell)", l):
                yield "eq"
            if match(r"a\(2\*?n", l):
                yield "double"
            if rec and match(r"a\(n\)=.*(a\(n-1\)|\^n|fibonacci|lucas|pell)", l):
                yield "strict"
            if rec and match(r"mod\(?\d|divisibleby\d", l):
                yield "strictmod"


if __name__ == "__main__":
    from collections import Counter

    print(Counter(x for s in D.values() for x in set(classes(s))))
