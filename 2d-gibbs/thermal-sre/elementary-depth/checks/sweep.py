"""Extra randomized consistency checks, run with python -B."""
from phases import main
from thermal import small_checks
from ports import checks
from balance import mark_checks
from prefix import checks as prefix_checks
from windows import checks as window_checks
from contextlib import redirect_stdout
from io import StringIO
import argparse
import ast
import numpy as np

def sweep(runs):
    w_thermal=0.
    w_ports=0.
    w_phase=0.
    n_phases=0
    n_pairs=0
    extra=0.
    wrong=1.
    wb=2.
    gap=2.
    for seed in range(8050,8050+runs):
        try:
            with redirect_stdout(StringIO()) as data:
                main(seed)
                lines=data.getvalue().splitlines()
                c=ast.literal_eval(lines[1])
                n_phases+=c["subtractions"]
                w_phase=max(w_phase,float(lines[2].split()[-1]))
                x=small_checks(seed)
                y,g,_=checks(seed)
                b=mark_checks(seed)
                pr,_,wr=prefix_checks(seed)
                win,wd=window_checks(seed)
                for sample in [b,pr,win]:
                    n_pairs+=sum(len(v) for v in sample.values())
                    extra=max(extra,max(max(v) for v in sample.values()))
                wrong=min(wrong,wr)
                wb=min(wb,wd)
                w_thermal=max(w_thermal,max(max(v) for v in x.values()))
                w_ports=max(w_ports,max(max(v) for v in y.values()))
                n_pairs+=sum(len(v) for v in x.values())+sum(len(v) for v in y.values())
                gap=min(gap,min(g))
        except Exception:
            print("Failure on seed",seed)
            raise
    print("Seed range",8050,8050+runs-1)
    print("Vector comparisons",18*runs)
    print("Phase subtractions",n_phases,"max vector error",w_phase)
    print("Matrix checks",n_pairs)
    print("Max thermal identity error",w_thermal)
    print("Max chain and filter error",w_ports)
    print("Max balance, prefix and window error",extra)
    print("Minimum reversed-multiplier discrepancy",wrong)
    print("Minimum omitted-work discrepancy",wb)
    print("Minimum finite weak parent gap",gap)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--runs",type=int,default=64)
    sweep(parser.parse_args().runs)
