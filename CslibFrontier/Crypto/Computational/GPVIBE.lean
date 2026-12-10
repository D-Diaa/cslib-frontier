/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.IBESim
public import CslibFrontier.Crypto.Computational.GPVIBE.IBESlot
public import CslibFrontier.Crypto.Computational.GPVIBE.IBEEager
public import CslibFrontier.Crypto.Computational.GPVIBE.IBE

/-!
# GPV '08 Dual-Regev Identity-Based Encryption

Root module re-exporting the idealized adaptive random-oracle security proof and `IBE` scheme
for the Gentry–Peikert–Vaikuntanathan Dual-Regev IBE construction
([GentryPeikertVaikuntanathan2008], Section 7.2):

* `CslibFrontier.Crypto.Computational.GPVIBE.IBESim`: adaptive ROM game `gpvIBEGame`, preimage
  and syndrome hops `gpvIBE_hop03_advantage_le`, and target-slot guess identity
  `gpvIBE_game3_eq_mul_game4`.
* `CslibFrontier.Crypto.Computational.GPVIBE.IBESlot`: active-abort and target-slot pre-sampling
  equivalences (`gpvIBE_game4_eq_game4a`, `gpvIBE_game4a_eq_preSlot`).
* `CslibFrontier.Crypto.Computational.GPVIBE.IBEEager`: trapdoor-free simulator `gpvIBELWEAdv` /
  `gpvIBELWEProb` and `(m + 1)`-sample Decision-LWE reduction `gpvIBE_preSlot_unif_to_lwe_le`.
* `CslibFrontier.Crypto.Computational.GPVIBE.IBE`: `gpvIBE`, zero-error `IBE.Correct`
  (`gpvIBE_correct`), and concrete adaptive ROM IND-ID-CPA security theorem
  (`gpvIBE_ind_id_cpa_advantage_le`).
-/
