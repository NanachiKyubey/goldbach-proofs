import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_09
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_10
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_11
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_12
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_13

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

def quadMassHi28Table (j : Nat) : Int :=
  match j with
  | 225 => 44338028518998916655075255
  | 226 => 44172014215316394084117770
  | 227 => 44232160051668530583227323
  | 228 => 43930913798298638302379809
  | 229 => 43605722136876208438632962
  | 230 => 43604971978738988448489571
  | 231 => 43393911977360432045458822
  | 232 => 43179184424601119042798637
  | 233 => 43117539401178819957144014
  | 234 => 42748700987515250388659648
  | 235 => 42598961863823176088209130
  | 236 => 42357138766068869809506807
  | 237 => 42414821113357214750964690
  | 238 => 42090081303070720741540490
  | 239 => 41729441693977181508242910
  | 240 => 42065538075402652003937006
  | 241 => 41441107659343748874077498
  | 242 => 41353963079540555505413689
  | 243 => 41265745927164049476178694
  | 244 => 41033034409137004211969598
  | 245 => 40871776033623432956170238
  | 246 => 40685676111047881636181323
  | 247 => 40681566188701433752059164
  | 248 => 40418368211340352401514595
  | 249 => 40072471908634764651932985
  | 250 => 40075784756546116042323125
  | 251 => 39865932125860165820740266
  | 252 => 39876121652224186866751594
  | 253 => 39603754234996538993920473
  | 254 => 39377531066569722766874649
  | 255 => 39305380936669854441204609
  | 256 => 39152944094393536110317666
  | 257 => 38934351383347633096417553
  | 258 => 38792473268557925623830322
  | 259 => 38781087033225430481353774
  | 260 => 38462358900128852621020341
  | 261 => 38439159937161781544542539
  | 262 => 38256299109927819953159224
  | 263 => 38015023041005867006822371
  | 264 => 37941660463735888362184811
  | 265 => 37814495980106550391295343
  | 266 => 37627061997779808238345741
  | 267 => 37600339296391134609000785
  | 268 => 37356323330379306890457005
  | 269 => 37241659359673404338155972
  | 270 => 37085719360578579397568644
  | 271 => 36945862766329392964113127
  | 272 => 36828057377905192159962917
  | 273 => 36676138536859518403656407
  | 274 => 36577097579715394376644653
  | 275 => 36432033716842747090045735
  | 276 => 36355577947196143442708107
  | 277 => 36144051169366403871401730
  | 278 => 35956663052466911500912169
  | 279 => 35915893231892586502653089
  | 280 => 35839737961771013179194494
  | 281 => 35628058226421973013404726
  | 282 => 35507408462100340569436346
  | 283 => 35402258975407884096809244
  | 284 => 35273597910310452086955814
  | 285 => 35122382778383649031872931
  | 286 => 35041365226116949186545338
  | 287 => 34885334845583803917074522
  | 288 => 34770516820024867217959688
  | 289 => 34698166940861385727564662
  | 290 => 34538091305342473469182226
  | 291 => 34406292960352699905919773
  | 292 => 34311202351073772620517976
  | 293 => 34164463041533420659970811
  | 294 => 34091841533315563449090044
  | 295 => 33939673025415006933792242
  | 296 => 33859772237373081376217435
  | 297 => 33719529774279192680562344
  | 298 => 33589219076243021363563498
  | 299 => 33518518958694475561804589
  | 300 => 33381977191080388969409657
  | 301 => 33292008255590482384471766
  | 302 => 33154225590159314263040739
  | 303 => 33052485280014992265765113
  | 304 => 32969605211912990544859740
  | _ => 0

private theorem quadMassHi28Table_eq_off : ∀ (d : Nat), d < 80 → certQuadMassHi28 (d + 225) = quadMassHi28Table (d + 225)
  | 0, _ => certQuadMassHi28_225
  | 1, _ => certQuadMassHi28_226
  | 2, _ => certQuadMassHi28_227
  | 3, _ => certQuadMassHi28_228
  | 4, _ => certQuadMassHi28_229
  | 5, _ => certQuadMassHi28_230
  | 6, _ => certQuadMassHi28_231
  | 7, _ => certQuadMassHi28_232
  | 8, _ => certQuadMassHi28_233
  | 9, _ => certQuadMassHi28_234
  | 10, _ => certQuadMassHi28_235
  | 11, _ => certQuadMassHi28_236
  | 12, _ => certQuadMassHi28_237
  | 13, _ => certQuadMassHi28_238
  | 14, _ => certQuadMassHi28_239
  | 15, _ => certQuadMassHi28_240
  | 16, _ => certQuadMassHi28_241
  | 17, _ => certQuadMassHi28_242
  | 18, _ => certQuadMassHi28_243
  | 19, _ => certQuadMassHi28_244
  | 20, _ => certQuadMassHi28_245
  | 21, _ => certQuadMassHi28_246
  | 22, _ => certQuadMassHi28_247
  | 23, _ => certQuadMassHi28_248
  | 24, _ => certQuadMassHi28_249
  | 25, _ => certQuadMassHi28_250
  | 26, _ => certQuadMassHi28_251
  | 27, _ => certQuadMassHi28_252
  | 28, _ => certQuadMassHi28_253
  | 29, _ => certQuadMassHi28_254
  | 30, _ => certQuadMassHi28_255
  | 31, _ => certQuadMassHi28_256
  | 32, _ => certQuadMassHi28_257
  | 33, _ => certQuadMassHi28_258
  | 34, _ => certQuadMassHi28_259
  | 35, _ => certQuadMassHi28_260
  | 36, _ => certQuadMassHi28_261
  | 37, _ => certQuadMassHi28_262
  | 38, _ => certQuadMassHi28_263
  | 39, _ => certQuadMassHi28_264
  | 40, _ => certQuadMassHi28_265
  | 41, _ => certQuadMassHi28_266
  | 42, _ => certQuadMassHi28_267
  | 43, _ => certQuadMassHi28_268
  | 44, _ => certQuadMassHi28_269
  | 45, _ => certQuadMassHi28_270
  | 46, _ => certQuadMassHi28_271
  | 47, _ => certQuadMassHi28_272
  | 48, _ => certQuadMassHi28_273
  | 49, _ => certQuadMassHi28_274
  | 50, _ => certQuadMassHi28_275
  | 51, _ => certQuadMassHi28_276
  | 52, _ => certQuadMassHi28_277
  | 53, _ => certQuadMassHi28_278
  | 54, _ => certQuadMassHi28_279
  | 55, _ => certQuadMassHi28_280
  | 56, _ => certQuadMassHi28_281
  | 57, _ => certQuadMassHi28_282
  | 58, _ => certQuadMassHi28_283
  | 59, _ => certQuadMassHi28_284
  | 60, _ => certQuadMassHi28_285
  | 61, _ => certQuadMassHi28_286
  | 62, _ => certQuadMassHi28_287
  | 63, _ => certQuadMassHi28_288
  | 64, _ => certQuadMassHi28_289
  | 65, _ => certQuadMassHi28_290
  | 66, _ => certQuadMassHi28_291
  | 67, _ => certQuadMassHi28_292
  | 68, _ => certQuadMassHi28_293
  | 69, _ => certQuadMassHi28_294
  | 70, _ => certQuadMassHi28_295
  | 71, _ => certQuadMassHi28_296
  | 72, _ => certQuadMassHi28_297
  | 73, _ => certQuadMassHi28_298
  | 74, _ => certQuadMassHi28_299
  | 75, _ => certQuadMassHi28_300
  | 76, _ => certQuadMassHi28_301
  | 77, _ => certQuadMassHi28_302
  | 78, _ => certQuadMassHi28_303
  | 79, _ => certQuadMassHi28_304
  | _ + 80, h => by exfalso; lia

theorem quadMassHi28Table_eq {j : Nat} (h1 : 225 ≤ j) (h2 : j ≤ 304) :
    certQuadMassHi28 j = quadMassHi28Table j := by
  have hj : j = (j - 225) + 225 := by lia
  rw [hj]
  exact quadMassHi28Table_eq_off (j - 225) (by lia)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
