# Independent seventh-drop near-saturation audit

JA20261201 and GPT · Independent review and native replay. Prior general predicates audited in [unrestricted two-finite-factor and sixth-drop audit](q32-sixth-independent-audit.md).

## Seventh-drop near saturation

For E≤111 and h≥7, the strict resource inequality E≥15h+s+1 first forces h=7. If s≤3, the existing full-length theorem rules out this counterexample; if H≤2, the newly checked unrestricted H≤2 theorem does so. The sole remaining s is 4, H=3. Integer R>45 and R<48 gives R46 or47, corresponding to E110 or111. Schur gives 4≤a≤6. Defect a>s has σmax(X)≥4, and the general Gram multiplicity bound gives w≥13a+2≥67: therefore r≤E−67−4=R−7. A separate exact rational calculation (f7def.py) verifies the constrained volume cap for every r≤39 at R46, and r≤40 at R47; maximum caps have integer-part bit lengths 184 and189, respectively, strictly below the required square 2^192. The same calculation does not exclude arbitrary r: rank bound is essential.

For semisimple a=s=4, W54 gives w≥54, hence rank bound R+6 and r≤52/53. The inherited q32 integer J primary LP has H=3 with targets 96 ln2/R and 90 ln2/R. Rank/eta endpoint prechecks are recomputed for the particular R. Independent integer-domain count yields 34514 roots at R46 and 36274 at R47. Independent R46 diagnostic traversal (only output path changed, not the predicates) returned exact expected counts: 41202 visits, 3344 splits, 37858 leaves, histogram [0,24562,1382,3349,156,230,0,0,8179,0], no unresolved. R47 diagnostic currently leaves 164 unresolved roots, hence the correct global conclusion is 111≤F7≤112, with E111 only in the stated semisimple branch. Not a proof of F7=112, nor an assertion that any of those relaxation boxes are realizable.
Final pinned q32-seventh-near.js SHA256 5db9bbf349ccf12854083dac7916858acb96b157d9786d9c495cc5b813e1ef01 independently passed both defective branches and R46 semisimple with exact same counts, no pending.

[Main theorem](../Ideal-Seventh-Drop.md) · [native independent receipt](q32-seventh-independent-replay.log).
