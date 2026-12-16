#!/usr/bin/env python3
"""Emit formal/RhAttack/OnlineZetaJ1DerivBoxOut.lean — the J1-out WIDE
derivative certificate: simDerivSum on the gap box
  sigma in [460937/10^6, 531250/10^6],  t in [TLO_DB, THI_OUT]
with THI_OUT = max tau_{R+3/100} over the gap (exact Fraction, slack-rounded
outward by the data layer).  Feeds the `hge` hypothesis of
`OnlineZetaJ1Deriv.etaEuler_im_sub_ge` for the outer-band GAP chain
  im(t) >= im(tauIn sigma) + DLO_OUT * (t - tauIn sigma).

Additive discipline: reuses cert5e5_imemit.emit_deriv_box_module verbatim
(namespace + docstring patched after emission); cert5e4_imcells /
cert5e5_dercells are NOT modified (band_t_range patched in-memory only).
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import cert5e4_imcells as C4
import cert5e5_dercells as C5
import cert5e5_imemit as IE
from cert5e4_imcells import _tau_range, R_mp, ETAmp

GAP_A, GAP_B = 460937, 531250
_d = json.load(open('/tmp/d8b_consts.json'))
TLO_DB = F(_d['tlo_db'][0], _d['tlo_db'][1])

Rp_mp = R_mp + ETAmp
_tlo, THI_OUT = _tau_range(Rp_mp, GAP_A, GAP_B)
print(f"TLO_DB  = {float(TLO_DB):.10f}")
print(f"THI_OUT = {float(THI_OUT):.10f}  (exact: {THI_OUT.numerator}/{THI_OUT.denominator})")
print(f"tau_in min over gap (data layer) = {float(_tlo):.10f}")
assert TLO_DB <= _tlo, (float(TLO_DB), float(_tlo))

# patch the t-range in BOTH namespaces that bind band_t_range by value
def _patched(ai, bi):
    return TLO_DB, THI_OUT
C4.band_t_range = _patched
C5.band_t_range = _patched
# also the imcells-internal deriv_cell path uses C4's own global
dlo, dhi, box = C4.deriv_cell(GAP_A, GAP_B)
print(f"dlo = {float(dlo):.6f}   dhi = {float(dhi):.6f}   box = {[float(x) for x in box]}")
assert dlo > 0, "outer DerivBox infeasible"

text = IE.emit_deriv_box_module(GAP_A, GAP_B, 49, with_sum=(dlo, dhi))
# namespace + docstring patch
text = text.replace("OnlineZetaJ1DerivBox", "OnlineZetaJ1DerivBoxOut")
text = text.replace(
    "/- NO RH CLAIM. J1-in band im mechanism: the WIDE derivative certificate",
    "/- NO RH CLAIM. J1-out band im mechanism: the WIDE derivative certificate")
text = text.replace(
    f"   t ∈ [{float(box[2]):.7f}, {float(box[3]):.7f}]  =  [min τ_in, max τ_out]).",
    f"   t ∈ [{float(box[2]):.7f}, {float(box[3]):.7f}]"
    "  =  [min τ_in, max τ_(R+3/100)]).")
text = text.replace(
    "   The derivative bound is robust (dlo > 0 for the whole gap), so this",
    "   The derivative bound is robust (dlo > 0 for the whole gap x outer t-range),")
text = text.replace(
    "   the `hge` hypothesis of `OnlineZetaJ1Deriv.etaEuler_im_pos_of_edge`.",
    "   the `hge` hypothesis of `OnlineZetaJ1Deriv.etaEuler_im_sub_ge` (J1-out GAP chain).")

OUT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    '..', '..', 'formal', 'RhAttack',
                                    'OnlineZetaJ1DerivBoxOut.lean'))
with open(OUT, 'w') as f:
    f.write(text)
print(f"wrote {OUT} ({len(text.splitlines())} lines)")

# stash the exact dlo/dhi for the D9c assembly emitter
json.dump({'dlo': [dlo.numerator, dlo.denominator],
           'dhi': [dhi.numerator, dhi.denominator],
           'TLO': [TLO_DB.numerator, TLO_DB.denominator],
           'THI': [THI_OUT.numerator, THI_OUT.denominator]},
          open('/tmp/d9_dbox.json', 'w'))
print("wrote /tmp/d9_dbox.json")
