"""cvc5 (second solver) on steps 0-8 of the hand proof, exported from check_proof.py; 8 s limit each."""
import z3, io, contextlib, cvc5, time
src=open('check_proof.py').read().split('# Part D')[0]
src=src.replace("    print(f'{str(r):7}","    open('steps/'+name.split(':')[0].replace(' ','_')+'.smt2','w').write('(set-logic QF_NRA)\\n'+s.to_smt2())\n    print(f'{str(r):7}")
with contextlib.redirect_stdout(io.StringIO()): exec(src)
for n in range(9):
    s=cvc5.Solver(cvc5.TermManager()); s.setOption('tlimit-per','8000')
    p=cvc5.InputParser(s); p.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6,f'steps/step_{n}.smt2'); sm=p.getSymbolManager(); t0=time.time()
    while True:
        c=p.nextCommand()
        if c.isNull(): break
        r=str(c.invoke(s,sm)).strip()
        if r and r!='success': print('cvc5 step',n,r,f'{time.time()-t0:.2f}s',flush=True)
