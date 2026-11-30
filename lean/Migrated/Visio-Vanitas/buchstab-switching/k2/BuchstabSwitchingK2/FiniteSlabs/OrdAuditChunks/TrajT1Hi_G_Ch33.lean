import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch32
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1589
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1590
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1591
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1592
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1593
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1594
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1595
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1596
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1597
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1598
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1599
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1600
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1601
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1602
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1603
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1604
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1605
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1606
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1607
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1608
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1609
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1610
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1611
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1612
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1613
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1614
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1615
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1616
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1617
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1618
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1619
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1620
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1621
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1622
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1623
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1624
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1625
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1626
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1627
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1628
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1629
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1630
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1631

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem g_306_eq : runGapDp18 (bins18For 1) 306 1962 = g_306 := runGapDp18_step (by decide) g_305_eq gstep_306
theorem g_307_eq : runGapDp18 (bins18For 1) 307 1962 = g_307 := runGapDp18_step (by decide) g_306_eq gstep_307
theorem g_308_eq : runGapDp18 (bins18For 1) 308 1962 = g_308 := runGapDp18_step (by decide) g_307_eq gstep_308
theorem g_309_eq : runGapDp18 (bins18For 1) 309 1962 = g_309 := runGapDp18_step (by decide) g_308_eq gstep_309
theorem g_310_eq : runGapDp18 (bins18For 1) 310 1962 = g_310 := runGapDp18_step (by decide) g_309_eq gstep_310
theorem g_311_eq : runGapDp18 (bins18For 1) 311 1962 = g_311 := runGapDp18_step (by decide) g_310_eq gstep_311
theorem g_312_eq : runGapDp18 (bins18For 1) 312 1962 = g_312 := runGapDp18_step (by decide) g_311_eq gstep_312
theorem g_313_eq : runGapDp18 (bins18For 1) 313 1962 = g_313 := runGapDp18_step (by decide) g_312_eq gstep_313
theorem g_314_eq : runGapDp18 (bins18For 1) 314 1962 = g_314 := runGapDp18_step (by decide) g_313_eq gstep_314
theorem g_315_eq : runGapDp18 (bins18For 1) 315 1962 = g_315 := runGapDp18_step (by decide) g_314_eq gstep_315
theorem g_316_eq : runGapDp18 (bins18For 1) 316 1962 = g_316 := runGapDp18_step (by decide) g_315_eq gstep_316
theorem g_317_eq : runGapDp18 (bins18For 1) 317 1962 = g_317 := runGapDp18_step (by decide) g_316_eq gstep_317
theorem g_318_eq : runGapDp18 (bins18For 1) 318 1962 = g_318 := runGapDp18_step (by decide) g_317_eq gstep_318
theorem g_319_eq : runGapDp18 (bins18For 1) 319 1962 = g_319 := runGapDp18_step (by decide) g_318_eq gstep_319
theorem g_320_eq : runGapDp18 (bins18For 1) 320 1962 = g_320 := runGapDp18_step (by decide) g_319_eq gstep_320
theorem g_321_eq : runGapDp18 (bins18For 1) 321 1962 = g_321 := runGapDp18_step (by decide) g_320_eq gstep_321
theorem g_322_eq : runGapDp18 (bins18For 1) 322 1962 = g_322 := runGapDp18_step (by decide) g_321_eq gstep_322
theorem g_323_eq : runGapDp18 (bins18For 1) 323 1962 = g_323 := runGapDp18_step (by decide) g_322_eq gstep_323
theorem g_324_eq : runGapDp18 (bins18For 1) 324 1962 = g_324 := runGapDp18_step (by decide) g_323_eq gstep_324
theorem g_325_eq : runGapDp18 (bins18For 1) 325 1962 = g_325 := runGapDp18_step (by decide) g_324_eq gstep_325
theorem g_326_eq : runGapDp18 (bins18For 1) 326 1962 = g_326 := runGapDp18_step (by decide) g_325_eq gstep_326
theorem g_327_eq : runGapDp18 (bins18For 1) 327 1962 = g_327 := runGapDp18_step (by decide) g_326_eq gstep_327
theorem g_328_eq : runGapDp18 (bins18For 1) 328 1962 = g_328 := runGapDp18_step (by decide) g_327_eq gstep_328
theorem g_329_eq : runGapDp18 (bins18For 1) 329 1962 = g_329 := runGapDp18_step (by decide) g_328_eq gstep_329
theorem g_330_eq : runGapDp18 (bins18For 1) 330 1962 = g_330 := runGapDp18_step (by decide) g_329_eq gstep_330
theorem g_331_eq : runGapDp18 (bins18For 1) 331 1962 = g_331 := runGapDp18_step (by decide) g_330_eq gstep_331
theorem g_332_eq : runGapDp18 (bins18For 1) 332 1962 = g_332 := runGapDp18_step (by decide) g_331_eq gstep_332
theorem g_333_eq : runGapDp18 (bins18For 1) 333 1962 = g_333 := runGapDp18_step (by decide) g_332_eq gstep_333
theorem g_334_eq : runGapDp18 (bins18For 1) 334 1962 = g_334 := runGapDp18_step (by decide) g_333_eq gstep_334
theorem g_335_eq : runGapDp18 (bins18For 1) 335 1962 = g_335 := runGapDp18_step (by decide) g_334_eq gstep_335
theorem g_336_eq : runGapDp18 (bins18For 1) 336 1962 = g_336 := runGapDp18_step (by decide) g_335_eq gstep_336
theorem g_337_eq : runGapDp18 (bins18For 1) 337 1962 = g_337 := runGapDp18_step (by decide) g_336_eq gstep_337
theorem g_338_eq : runGapDp18 (bins18For 1) 338 1962 = g_338 := runGapDp18_step (by decide) g_337_eq gstep_338
theorem g_339_eq : runGapDp18 (bins18For 1) 339 1962 = g_339 := runGapDp18_step (by decide) g_338_eq gstep_339
theorem g_340_eq : runGapDp18 (bins18For 1) 340 1962 = g_340 := runGapDp18_step (by decide) g_339_eq gstep_340
theorem g_341_eq : runGapDp18 (bins18For 1) 341 1962 = g_341 := runGapDp18_step (by decide) g_340_eq gstep_341
theorem g_342_eq : runGapDp18 (bins18For 1) 342 1962 = g_342 := runGapDp18_step (by decide) g_341_eq gstep_342
theorem g_343_eq : runGapDp18 (bins18For 1) 343 1962 = g_343 := runGapDp18_step (by decide) g_342_eq gstep_343
theorem g_344_eq : runGapDp18 (bins18For 1) 344 1962 = g_344 := runGapDp18_step (by decide) g_343_eq gstep_344
theorem g_345_eq : runGapDp18 (bins18For 1) 345 1962 = g_345 := runGapDp18_step (by decide) g_344_eq gstep_345
theorem g_346_eq : runGapDp18 (bins18For 1) 346 1962 = g_346 := runGapDp18_step (by decide) g_345_eq gstep_346
theorem g_347_eq : runGapDp18 (bins18For 1) 347 1962 = g_347 := runGapDp18_step (by decide) g_346_eq gstep_347
theorem g_348_eq : runGapDp18 (bins18For 1) 348 1962 = g_348 := runGapDp18_step (by decide) g_347_eq gstep_348

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
