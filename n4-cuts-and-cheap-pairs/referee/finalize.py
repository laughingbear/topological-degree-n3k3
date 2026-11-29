#!/usr/bin/env python3
"""Exact re-check of search results:  finalize.py runs/climb_*.json ...   (integer maps as stored, exactA.analyse)"""
import sys, json, random
sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import exactA
for f in sys.argv[1:]:
    J=json.load(open(f)); C=J["C"] if isinstance(J,dict) else J
    print("==",f); exactA.analyse(f.split("/")[-1],C,random.Random(1))
    print("   C =",json.dumps(C))
