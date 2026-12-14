import html
import re


def tables(file):
    src = open(file).read()
    for t in re.findall("<table.*?</table>", src, re.DOTALL):
        yield [
            [
                html.unescape(re.sub("<[^>]*>", "", c)).strip()
                for c in re.findall("<t[dh].*?>(.*?)</t[dh]>", r, re.DOTALL)
            ]
            for r in re.findall("<tr.*?>(.*?)</tr>", t, re.DOTALL)
        ]


if __name__ == "__main__":
    for t in tables("/tmp/sier"):
        print(len(t), str(t[0])[:200])
