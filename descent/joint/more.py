from refute import check,concurrent,json
if __name__=='__main__':
    rows=[json.loads(l)[0] for file in ['stress.log','cross.log'] for l in open(file)]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for row in pool.map(check,[r for r in rows if r[2]=='unknown' and r[-1]]):print(row,flush=True)
