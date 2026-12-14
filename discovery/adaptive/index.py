import json
import re
import tarfile

out = {}
with tarfile.open("/tmp/entries.tgz", "r|gz") as t:
    for m in t:
        if m.name.endswith(".seq"):
            s = t.extractfile(m).read().decode()
            if re.search("conject", s, re.IGNORECASE):
                out[m.name.split("/")[-1][:7]] = s
json.dump(out, open("/tmp/corpus", "w"))
print(len(out))
