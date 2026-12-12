"""Rebuild p387/out/census_real_idx.json: indices (in census385_states order) of census states that come from coordinates.
Selection used in P387 (by census set name): stored, bwwalks, tight, walks.  NOTE: the wave1 'realA' walk states
(w378_realA_*.json) are also coordinate states but were NOT included; this only makes the 'real only' tests use fewer states.
usage: python3 realidx387.py CENSUS385_STATES.json OUT.json [--with-realA]"""
import sys, json
if __name__ == '__main__':
    st = json.load(open(sys.argv[1]))['kept']; sets = {'stored', 'bwwalks', 'tight', 'walks'}
    extra = '--with-realA' in sys.argv
    idx = [i for i, r in enumerate(st) if r['set'] in sets or (extra and r['set'] == 'wave1' and 'realA' in r['src'])]
    json.dump(dict(note='indices (in census385_states order) of census states that come from coordinates', idx=idx), open(sys.argv[2], 'w'))
    print('%d indices written to %s' % (len(idx), sys.argv[2]))
