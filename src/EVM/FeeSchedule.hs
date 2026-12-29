module EVM.FeeSchedule where

import Data.Vector.Unboxed qualified as VU
import Data.Word (Word64)

data FeeSchedule n = FeeSchedule
  { g_zero :: n
  , g_base :: n
  , g_verylow :: n
  , g_low :: n
  , g_mid :: n
  , g_high :: n
  , g_extcode :: n
  , g_sload :: n
  , g_jumpdest :: n
  , g_storage_write :: n
  , r_sclear :: n
  , g_selfdestruct :: n
  , r_selfdestruct :: n
  , g_create :: n
  , g_account_write :: n
  , g_call :: n
  , g_callvalue :: n
  , g_callstipend :: n
  , g_exp :: n
  , g_expbyte :: n
  , g_memory :: n
  , g_txcreate :: n
  , g_txvalue :: n
  , g_txdatazero :: n
  , g_txdatanonzero :: n
  , g_transaction :: n
  , g_log :: n
  , g_logdata :: n
  , g_logtopic :: n
  , g_sha3 :: n
  , g_sha3word :: n
  , g_initcodeword :: n
  , g_copy :: n
  , g_blockhash :: n
  , g_quaddivisor :: n
  , g_ecadd :: n
  , g_ecmul :: n
  , g_pairing_point :: n
  , g_pairing_base :: n
  , g_fround :: n
  , g_point_evaluation :: n
  , g_bls_g1add :: n
  , g_bls_g2add :: n
  , g_bls_g1msm_base :: n
  , g_bls_g2msm_base :: n
  , g_bls_pairing_base :: n
  , g_bls_pairing_point :: n
  , g_bls_map_fp_to_g1 :: n
  , g_bls_map_fp2_to_g2 :: n
  , g_p256_verify :: n
  , r_block :: n
  , g_cold_sload :: n
  , g_cold_account_access :: n
  , g_warm_storage_read :: n
  , g_access_list_address :: n
  , g_access_list_storage_key :: n
  , g_txdatafloor :: n
  , g_txauth :: n
  } deriving Show

feeSchedule :: Num n => FeeSchedule n
feeSchedule = FeeSchedule
  { g_zero = 0
  , g_base = 2
  , g_verylow = 3
  , g_low = 5
  , g_mid = 8
  , g_high = 10
  , g_extcode = 100
  , g_sload = 100
  , g_jumpdest = 1
  , g_storage_write = 10000
  , r_sclear = 11616
  , g_selfdestruct = 5000
  , r_selfdestruct = 24000
  , g_create = 12000
  , g_account_write = 9000
  , g_call = 3000
  , g_callvalue = 11300
  , g_callstipend = 2300
  , g_exp = 10
  , g_expbyte = 50
  , g_memory = 3
  , g_txcreate = 12000
  , g_txvalue = 6000
  , g_txdatazero = 4
  , g_txdatanonzero = 16
  , g_transaction = 12000
  , g_log = 375
  , g_logdata = 8
  , g_logtopic = 375
  , g_sha3 = 30
  , g_sha3word = 6
  , g_initcodeword = 2
  , g_copy = 3
  , g_blockhash = 20
  , g_quaddivisor = 20
  , g_ecadd = 150
  , g_ecmul = 6000
  , g_pairing_point = 34000
  , g_pairing_base = 45000
  , g_fround = 1
  , g_point_evaluation = 50000
  , g_bls_g1add = 375
  , g_bls_g2add = 600
  , g_bls_g1msm_base = 12000
  , g_bls_g2msm_base = 22500
  , g_bls_pairing_base = 37700
  , g_bls_pairing_point = 32600
  , g_bls_map_fp_to_g1 = 5500
  , g_bls_map_fp2_to_g2 = 23800
  , g_p256_verify = 6900
  , r_block = 2000000000000000000
  , g_cold_sload = 2100
  , g_cold_account_access = 3000
  , g_warm_storage_read = 100
  , g_access_list_address = 2900
  , g_access_list_storage_key = 2000
  , g_txdatafloor = 64  -- per calldata or access list byte
  , g_txauth = 7816
  }

-- EIP-2537 prices complete pairs even when execution will reject a trailing fragment.
blsMsmCost :: VU.Vector Word64 -> Word64 -> Word64 -> Word64
blsMsmCost _ _ 0 = 0
blsMsmCost discounts base k =
  let discount = discounts VU.! (fromIntegral (min k 128) - 1)
  in k * base * discount `div` 1000

blsG1MsmDiscountTable :: VU.Vector Word64
blsG1MsmDiscountTable = VU.fromList
  [ 1000, 949, 848, 797, 764, 750, 738, 728, 719, 712
  , 705, 698, 692, 687, 682, 677, 673, 669, 665, 661
  , 658, 654, 651, 648, 645, 642, 640, 637, 635, 632
  , 630, 627, 625, 623, 621, 619, 617, 615, 613, 611
  , 609, 608, 606, 604, 603, 601, 599, 598, 596, 595
  , 593, 592, 591, 589, 588, 586, 585, 584, 582, 581
  , 580, 579, 577, 576, 575, 574, 573, 572, 570, 569
  , 568, 567, 566, 565, 564, 563, 562, 561, 560, 559
  , 558, 557, 556, 555, 554, 553, 552, 551, 550, 549
  , 548, 547, 547, 546, 545, 544, 543, 542, 541, 540
  , 540, 539, 538, 537, 536, 536, 535, 534, 533, 532
  , 532, 531, 530, 529, 528, 528, 527, 526, 525, 525
  , 524, 523, 522, 522, 521, 520, 520, 519
  ]

blsG2MsmDiscountTable :: VU.Vector Word64
blsG2MsmDiscountTable = VU.fromList
  [ 1000, 1000, 923, 884, 855, 832, 812, 796, 782, 770
  , 759, 749, 740, 732, 724, 717, 711, 704, 699, 693
  , 688, 683, 679, 674, 670, 666, 663, 659, 655, 652
  , 649, 646, 643, 640, 637, 634, 632, 629, 627, 624
  , 622, 620, 618, 615, 613, 611, 609, 607, 606, 604
  , 602, 600, 598, 597, 595, 593, 592, 590, 589, 587
  , 586, 584, 583, 582, 580, 579, 578, 576, 575, 574
  , 573, 571, 570, 569, 568, 567, 566, 565, 563, 562
  , 561, 560, 559, 558, 557, 556, 555, 554, 553, 552
  , 552, 551, 550, 549, 548, 547, 546, 545, 545, 544
  , 543, 542, 541, 541, 540, 539, 538, 537, 537, 536
  , 535, 535, 534, 533, 532, 532, 531, 530, 530, 529
  , 528, 528, 527, 526, 526, 525, 524, 524
  ]
