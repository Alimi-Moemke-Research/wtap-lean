module

public import Taper.Data
public import Taper.Inputs

@[expose] public section

namespace WTAP.Taper.Result
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def ys : Potentials d := fun i => #[y0,y1,y2,y3,y4,y5,y6,y7,y8][i.val]'(by exact i.isLt)
theorem basic : Base d := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem limits : boundaries d ys := by decide +kernel
theorem curves : ∀ i : Fin d.Q, curveCheck d (ys i) = true := by decide +kernel

def z0 : Profile := ⟨w0,p0,p1⟩
theorem fit0 : good d 0 z0 = true := by decide +kernel
theorem refl0 : mirror d w0 w1 = true := by decide +kernel
theorem val0 : Vals d ys w0 := by decide +kernel
theorem val1 : Vals d ys w1 := by decide +kernel
theorem lone1_8 : Exam d y8 w1 (vert d y8 p1 48) := ⟨0x21300006b49d200023c00006cab30cf923d00006f669fd7623f000072244c14623f000074e4d2de923f000077adb9ed623f00007a7a45fd423f00007d4ecc7fd23f00008029feed524000008307744e2240000085eafe9fb240000088d64932724000008bcd1a0be24000008ec9bae81240000091ce801d8240000094d7ea33c240000097e96103724000009b00667b824000009e1f82f662400000a14ff2bf02400000a48bfffb32400000a7d217b1e2400000ab214375a2400000ae88165792400000b2062135d2400000b592729982400000b930cf8792400000bcd1f0e9f2400000c0732a84a2400000c414766ac2400000c7b9dfc3c2400000cb610a2352400000cf083482d2400000d2af9e63b2400000d65fdbf472400000d693a400000000000000000230000000000000022,by decide +kernel⟩

def z1 : Profile := ⟨w2,p2,p3⟩
theorem fit1 : good d 1 z1 = true := by decide +kernel
theorem refl1 : mirror d w2 w3 = true := by decide +kernel
theorem val2 : Vals d ys w2 := by decide +kernel
theorem val3 : Vals d ys w3 := by decide +kernel

def z2 : Profile := ⟨w4,p4,p5⟩
theorem fit2 : good d 2 z2 = true := by decide +kernel
theorem refl2 : mirror d w4 w5 = true := by decide +kernel
theorem val4 : Vals d ys w4 := by decide +kernel
theorem val5 : Vals d ys w5 := by decide +kernel

def z3 : Profile := ⟨w6,p6,p7⟩
theorem fit3 : good d 3 z3 = true := by decide +kernel
theorem refl3 : mirror d w6 w7 = true := by decide +kernel
theorem val6 : Vals d ys w6 := by decide +kernel
theorem val7 : Vals d ys w7 := by decide +kernel

def z4 : Profile := ⟨w8,p8,p9⟩
theorem fit4 : good d 4 z4 = true := by decide +kernel
theorem refl4 : mirror d w8 w9 = true := by decide +kernel
theorem val8 : Vals d ys w8 := by decide +kernel
theorem val9 : Vals d ys w9 := by decide +kernel

def z5 : Profile := ⟨w10,p10,p11⟩
theorem fit5 : good d 5 z5 = true := by decide +kernel
theorem refl5 : mirror d w10 w11 = true := by decide +kernel
theorem val10 : Vals d ys w10 := by decide +kernel
theorem val11 : Vals d ys w11 := by decide +kernel

def z6 : Profile := ⟨w12,p12,p13⟩
theorem fit6 : good d 6 z6 = true := by decide +kernel
theorem refl6 : mirror d w12 w13 = true := by decide +kernel
theorem val12 : Vals d ys w12 := by decide +kernel
theorem val13 : Vals d ys w13 := by decide +kernel

def z7 : Profile := ⟨w14,p14,p15⟩
theorem fit7 : good d 7 z7 = true := by decide +kernel
theorem refl7 : mirror d w14 w15 = true := by decide +kernel
theorem val14 : Vals d ys w14 := by decide +kernel
theorem val15 : Vals d ys w15 := by decide +kernel

def z8 : Profile := ⟨w16,p16,p17⟩
theorem fit8 : good d 8 z8 = true := by decide +kernel
theorem refl8 : mirror d w16 w17 = true := by decide +kernel
theorem val16 : Vals d ys w16 := by decide +kernel
theorem val17 : Vals d ys w17 := by decide +kernel

def z9 : Profile := ⟨w18,p18,p19⟩
theorem fit9 : good d 9 z9 = true := by decide +kernel
theorem refl9 : mirror d w18 w19 = true := by decide +kernel
theorem val18 : Vals d ys w18 := by decide +kernel
theorem val19 : Vals d ys w19 := by decide +kernel

def z10 : Profile := ⟨w20,p20,p21⟩
theorem fit10 : good d 10 z10 = true := by decide +kernel
theorem refl10 : mirror d w20 w21 = true := by decide +kernel
theorem val20 : Vals d ys w20 := by decide +kernel
theorem val21 : Vals d ys w21 := by decide +kernel

def z11 : Profile := ⟨w22,p22,p23⟩
theorem fit11 : good d 11 z11 = true := by decide +kernel
theorem refl11 : mirror d w22 w23 = true := by decide +kernel
theorem val22 : Vals d ys w22 := by decide +kernel
theorem val23 : Vals d ys w23 := by decide +kernel

def z12 : Profile := ⟨w24,p24,p25⟩
theorem fit12 : good d 12 z12 = true := by decide +kernel
theorem refl12 : mirror d w24 w25 = true := by decide +kernel
theorem val24 : Vals d ys w24 := by decide +kernel
theorem val25 : Vals d ys w25 := by decide +kernel
theorem lone25_7 : Exam d y7 w25 (vert d y7 p25 36) := ⟨0x18f000050775d80018f0000518681ac71950000540eeff4319f0000569c914651a60000593059c7a1a700005bc877fc31a800005e653cf1b1ac00006105f6ea51b2000063aaf9e251bc00006651839e71c5000068ff6ce2f1ca00006bb3cd43a1cd00006e6d5b4771cf0000712a99d061d2000073ea268471d5000076af08da41de0000797b7b6521e600007c4b6b2a21e800007f25b39222120000820288a6b23d000084e23b8e523e000087cc32e0823f00008abf145d424000008db8e9da7240000090bb242d9240000093c34c4db240000096d168cc5240000099e67732724000009d01f55632400000a02c6fe482400000a364a4b2e2400000a6a740f952400000a9f2daa7f2400000ad4e7e42a2400000b0c7106fe2400000b44dfe24c2400000b7e7107822400000bb879eff92400000bf28ca19a2400000c2ca1446e2400000c66d689502400000ca1492f492400000cdbbbd5412400000d162fc7442400000d50bace712400000d693a4000000000000000002d000000000000002d,by decide +kernel⟩

def z13 : Profile := ⟨w26,p26,p27⟩
theorem fit13 : good d 13 z13 = true := by decide +kernel
theorem refl13 : mirror d w26 w27 = true := by decide +kernel
theorem val26 : Vals d ys w26 := by decide +kernel
theorem val27 : Vals d ys w27 := by decide +kernel

def z14 : Profile := ⟨w28,p28,p29⟩
theorem fit14 : good d 14 z14 = true := by decide +kernel
theorem refl14 : mirror d w28 w29 = true := by decide +kernel
theorem val28 : Vals d ys w28 := by decide +kernel
theorem val29 : Vals d ys w29 := by decide +kernel

def z15 : Profile := ⟨w30,p30,p31⟩
theorem fit15 : good d 15 z15 = true := by decide +kernel
theorem refl15 : mirror d w30 w31 = true := by decide +kernel
theorem val30 : Vals d ys w30 := by decide +kernel
theorem val31 : Vals d ys w31 := by decide +kernel

def z16 : Profile := ⟨w32,p32,p33⟩
theorem fit16 : good d 16 z16 = true := by decide +kernel
theorem refl16 : mirror d w32 w33 = true := by decide +kernel
theorem val32 : Vals d ys w32 := by decide +kernel
theorem val33 : Vals d ys w33 := by decide +kernel

def z17 : Profile := ⟨w34,p34,p35⟩
theorem fit17 : good d 17 z17 = true := by decide +kernel
theorem refl17 : mirror d w34 w35 = true := by decide +kernel
theorem val34 : Vals d ys w34 := by decide +kernel
theorem val35 : Vals d ys w35 := by decide +kernel

def z18 : Profile := ⟨w36,p36,p37⟩
theorem fit18 : good d 18 z18 = true := by decide +kernel
theorem refl18 : mirror d w36 w37 = true := by decide +kernel
theorem val36 : Vals d ys w36 := by decide +kernel
theorem val37 : Vals d ys w37 := by decide +kernel

def z19 : Profile := ⟨w38,p38,p39⟩
theorem fit19 : good d 19 z19 = true := by decide +kernel
theorem refl19 : mirror d w38 w39 = true := by decide +kernel
theorem val38 : Vals d ys w38 := by decide +kernel
theorem val39 : Vals d ys w39 := by decide +kernel

def z20 : Profile := ⟨w40,p40,p41⟩
theorem fit20 : good d 20 z20 = true := by decide +kernel
theorem refl20 : mirror d w40 w41 = true := by decide +kernel
theorem val40 : Vals d ys w40 := by decide +kernel
theorem val41 : Vals d ys w41 := by decide +kernel

def z21 : Profile := ⟨w42,p42,p43⟩
theorem fit21 : good d 21 z21 = true := by decide +kernel
theorem refl21 : mirror d w42 w43 = true := by decide +kernel
theorem val42 : Vals d ys w42 := by decide +kernel
theorem val43 : Vals d ys w43 := by decide +kernel

def z22 : Profile := ⟨w44,p44,p45⟩
theorem fit22 : good d 22 z22 = true := by decide +kernel
theorem refl22 : mirror d w44 w45 = true := by decide +kernel
theorem val44 : Vals d ys w44 := by decide +kernel
theorem val45 : Vals d ys w45 := by decide +kernel

def z23 : Profile := ⟨w46,p46,p47⟩
theorem fit23 : good d 23 z23 = true := by decide +kernel
theorem refl23 : mirror d w46 w47 = true := by decide +kernel
theorem val46 : Vals d ys w46 := by decide +kernel
theorem val47 : Vals d ys w47 := by decide +kernel

def z24 : Profile := ⟨w48,p48,p49⟩
theorem fit24 : good d 24 z24 = true := by decide +kernel
theorem refl24 : mirror d w48 w49 = true := by decide +kernel
theorem val48 : Vals d ys w48 := by decide +kernel
theorem val49 : Vals d ys w49 := by decide +kernel
theorem lone49_6 : Exam d y6 w49 (vert d y6 p49 24) := ⟨0x102000035a4e90001050000364c6083811100003892c77bc11b00003ae0ca0c611d00003d346306c12800003f8f882c8132000041efa81c313b00004453f352013c000046beb58da13d0000492f2f94814900004ba67e4bc14b00004e231592814e000050a1ee4bf163000053279cf89165000055b3b56d516f000058452dc4317100005adc0508e17a00005d76e1617180000060163357e188000062ba1c3ef1900000655fac1a61990000680b5d19419f00006abc761011a700006d74edf9b1a8000070314802e1ac000072efb8b311b1000075b1374b41ba0000787cc49ce1c300007b4a4f2f11cb00007e21ef2ac1cf000080fdd06921d0000083db94aee1d1000086c2935711d3000089b10efe41e000008ca914a501e400008fa87b981205000092aedf92f21f000095ba2e87222a000098cd4a1e522d00009be6a0cfd23300009f0965fcc2390000a23d87f8c2400000a57ca06062400000a8c51cba42400000ac1816bfa2400000af89645f52400000b3090253b2400000b6970b1a82400000ba2786ae82400000bdbecfc312400000c158804f62400000c4f46eada2400000c8905f15c2400000cc33a0b7e2400000cfdf362b62400000d3a0ea41b2400000d693a400000000000000000380000000000000038,by decide +kernel⟩

def z25 : Profile := ⟨w50,p50,p51⟩
theorem fit25 : good d 25 z25 = true := by decide +kernel
theorem refl25 : mirror d w50 w51 = true := by decide +kernel
theorem val50 : Vals d ys w50 := by decide +kernel
theorem val51 : Vals d ys w51 := by decide +kernel

def z26 : Profile := ⟨w52,p52,p53⟩
theorem fit26 : good d 26 z26 = true := by decide +kernel
theorem refl26 : mirror d w52 w53 = true := by decide +kernel
theorem val52 : Vals d ys w52 := by decide +kernel
theorem val53 : Vals d ys w53 := by decide +kernel

def z27 : Profile := ⟨w54,p54,p55⟩
theorem fit27 : good d 27 z27 = true := by decide +kernel
theorem refl27 : mirror d w54 w55 = true := by decide +kernel
theorem val54 : Vals d ys w54 := by decide +kernel
theorem val55 : Vals d ys w55 := by decide +kernel

def z28 : Profile := ⟨w56,p56,p57⟩
theorem fit28 : good d 28 z28 = true := by decide +kernel
theorem refl28 : mirror d w56 w57 = true := by decide +kernel
theorem val56 : Vals d ys w56 := by decide +kernel
theorem val57 : Vals d ys w57 := by decide +kernel

def z29 : Profile := ⟨w58,p58,p59⟩
theorem fit29 : good d 29 z29 = true := by decide +kernel
theorem refl29 : mirror d w58 w59 = true := by decide +kernel
theorem val58 : Vals d ys w58 := by decide +kernel
theorem val59 : Vals d ys w59 := by decide +kernel

def z30 : Profile := ⟨w60,p60,p61⟩
theorem fit30 : good d 30 z30 = true := by decide +kernel
theorem refl30 : mirror d w60 w61 = true := by decide +kernel
theorem val60 : Vals d ys w60 := by decide +kernel
theorem val61 : Vals d ys w61 := by decide +kernel
theorem lone61_5 : Exam d y5 w61 (vert d y5 p61 18) := ⟨0xbc0000283baec000c2000029d3bdca50c700002bf7d8d880d400002e21039350da000030521e7400e0000032882f6020e8000034c4015490eb000037079dc440f7000039501fd1b0f700003b9ffa59610600003df634a7f11300004052cb58511c000042b44143d1220000451a9e7711280000478796618132000049f97cb6213b00004c73a164813e00004ef038ab4140000051711198d150000053f94414615300005686c0b851580000591a57e3f16100005bb24cb6f16200005e4ee7cf116c000060ef86de7174000063946f97117d0000663adfa18183000068e89607b18900006b9c5c31e19200006e560c38419b0000711344ff61a4000073d2983f41a900007695fdef51ab00007962029bc1ae00007c32b0e871b800007f08e1bd61bf000081e4e3da21c8000084c6ce04f1d2000087b07462a1e200008aa3c53e71e400008d9f2a38e1ea000090a0baf191f3000093a9049401fb000096b7422701fe000099cc20df420100009ce748db22220000a00dc11bc2330000a348253382350000a68a205a52350000a9d46e6b62360000ad272e2432360000b081a69e12360000b3e0d59eb23c0000b74f9ca6223c0000bac8ee53b23f0000be4cf0d0123f0000c1e65ec8423f0000c58227ba223f0000c91f9eac923f0000ccc0188aa23f0000d0646e69423f0000d41ff709d23f0000d693a4000000000000000003e000000000000003d,by decide +kernel⟩

def z31 : Profile := ⟨w62,p62,p63⟩
theorem fit31 : good d 31 z31 = true := by decide +kernel
theorem refl31 : mirror d w62 w63 = true := by decide +kernel
theorem val62 : Vals d ys w62 := by decide +kernel
theorem val63 : Vals d ys w63 := by decide +kernel

def z32 : Profile := ⟨w64,p64,p65⟩
theorem fit32 : good d 32 z32 = true := by decide +kernel
theorem refl32 : mirror d w64 w65 = true := by decide +kernel
theorem val64 : Vals d ys w64 := by decide +kernel
theorem val65 : Vals d ys w65 := by decide +kernel

def z33 : Profile := ⟨w66,p66,p67⟩
theorem fit33 : good d 33 z33 = true := by decide +kernel
theorem refl33 : mirror d w66 w67 = true := by decide +kernel
theorem val66 : Vals d ys w66 := by decide +kernel
theorem val67 : Vals d ys w67 := by decide +kernel

def z34 : Profile := ⟨w68,p68,p69⟩
theorem fit34 : good d 34 z34 = true := by decide +kernel
theorem refl34 : mirror d w68 w69 = true := by decide +kernel
theorem val68 : Vals d ys w68 := by decide +kernel
theorem val69 : Vals d ys w69 := by decide +kernel

def z35 : Profile := ⟨w70,p70,p71⟩
theorem fit35 : good d 35 z35 = true := by decide +kernel
theorem refl35 : mirror d w70 w71 = true := by decide +kernel
theorem val70 : Vals d ys w70 := by decide +kernel
theorem val71 : Vals d ys w71 := by decide +kernel

def z36 : Profile := ⟨w72,p72,p73⟩
theorem fit36 : good d 36 z36 = true := by decide +kernel
theorem refl36 : mirror d w72 w73 = true := by decide +kernel
theorem val72 : Vals d ys w72 := by decide +kernel
theorem val73 : Vals d ys w73 := by decide +kernel
theorem lone73_4 : Exam d y4 w73 (vert d y4 p73 12) := ⟨0x7500001ad27480007b00001c45e843908100001e35e6a2b08b0000202c3b8f50900000222e661c3098000024385782b09c0000264ab978f0a400002863bdba50ac00002a83e9d320b400002ca9c09b30bc00002ed5a1a870c2000031082007a0c80000333f9f9800d50000357e0f5860dd000037c2fca570e400003a0e03dd30e800003c5f8accf0f200003eb84c1ca0f700004116d09950fd00004379aecc7102000045e1d908410c000048509246b11200004ac4adf8711b00004d40c47d412300004fbda29c31230000523e933ab139000054c5fd00113e0000575291f8f146000059e37c54714c00005c7b7caf715300005f18b0510159000061bcc0cda16100006464ff33d162000067126cd6f16c000069c4f78fa17100006c7ca23e917500006f37f5ebe17e000071f56b144188000074b5cd8e11900000777c521e819800007a49bc8aa1a300007d1bcca201a800007ff42905d1ac000082d1547461ad000085b6d04b91b1000088a32b7b81bb00008b9961dd01c700008e962940c1d10000919a1b2691dd000094a3d80581e5000097b4f0b371e600009acb65dbd1f100009de8ddcca1fb0000a1171e9192050000a453bf5b32110000a798fd8032180000aae5f15742210000ae3b51a5f22a0000b196fc7ec2340000b4f978ada23b0000b86d37b8523d0000bbe939e5c23d0000bf6f1a66923d0000c2fb7a7d523d0000c68e7e90223e0000ca2e9775123e0000cdd647eff23e0000d18a0097623e0000d5469407123e0000d693a400000000000000000450000000000000042,by decide +kernel⟩

def z37 : Profile := ⟨w74,p74,p75⟩
theorem fit37 : good d 37 z37 = true := by decide +kernel
theorem refl37 : mirror d w74 w75 = true := by decide +kernel
theorem val74 : Vals d ys w74 := by decide +kernel
theorem val75 : Vals d ys w75 := by decide +kernel

def z38 : Profile := ⟨w76,p76,p77⟩
theorem fit38 : good d 38 z38 = true := by decide +kernel
theorem refl38 : mirror d w76 w77 = true := by decide +kernel
theorem val76 : Vals d ys w76 := by decide +kernel
theorem val77 : Vals d ys w77 := by decide +kernel

def z39 : Profile := ⟨w78,p78,p79⟩
theorem fit39 : good d 39 z39 = true := by decide +kernel
theorem refl39 : mirror d w78 w79 = true := by decide +kernel
theorem val78 : Vals d ys w78 := by decide +kernel
theorem val79 : Vals d ys w79 := by decide +kernel
theorem lone79_3 : Exam d y3 w79 (vert d y3 p79 9) := ⟨0x560000141dd76000570000144a5da340590000160b94d4405f000017d846085068000019b8d059806c00001b9f8233307500001d8cf49ab07b00001f81334f60830000217e96a000890000238693ac508c00002595e481308e000027ac99f21097000029caab3f609c00002beea9bc10a000002e17b0c1d0a5000030484ef640aa0000327c7d6630ae000034b94c3980b6000036fd9b0150bf00003945981820ce00003b953a0b80dd00003deb64bbc0ec00004047874b90ef000042a9551540f10000450f23bea0fe0000477999c060ff000049ecd7cf610d00004c630be6610d00004ee18ee9011600005162484a6116000053e492a991230000566d9b9ed13b000058fab3a5913c00005b91967f313c00005e2a7466913c000060cad3a371470000636f9fdbf14a0000661b1ee7114e000068cd1167515700006b855c54c16100006e3f9cb9216a000070fa1942b173000073b49907917b00007674b54871830000793f92c7a18b00007c11d014c19400007eed86dd819c000081cf1961b1a4000084b67ec561ad000087a3efd3e1b400008a9720a971ba00008d911e2bc1bd00009092092ad1c400009399caa401d0000096a8582261da000099bd68aac1eb00009cd8efb3e1ef00009ffb20b3b1f10000a3258a3d81fe0000a65d8dff52080000a9a4178c02180000acf2b251221b0000b048e94392240000b3a4de2552320000b7055f5c82360000ba74dff132360000bdf129f612360000c1761920e2370000c50065b2c2370000c890e12b32370000cc3103de02370000cfd9691f623a0000d394392d223a0000d693a400000000000000000490000000000000045,by decide +kernel⟩

def z40 : Profile := ⟨w80,p80,p81⟩
theorem fit40 : good d 40 z40 = true := by decide +kernel
theorem refl40 : mirror d w80 w81 = true := by decide +kernel
theorem val80 : Vals d ys w80 := by decide +kernel
theorem val81 : Vals d ys w81 := by decide +kernel

def z41 : Profile := ⟨w82,p82,p83⟩
theorem fit41 : good d 41 z41 = true := by decide +kernel
theorem refl41 : mirror d w82 w83 = true := by decide +kernel
theorem val82 : Vals d ys w82 := by decide +kernel
theorem val83 : Vals d ys w83 := by decide +kernel

def z42 : Profile := ⟨w84,p84,p85⟩
theorem fit42 : good d 42 z42 = true := by decide +kernel
theorem refl42 : mirror d w84 w85 = true := by decide +kernel
theorem val84 : Vals d ys w84 := by decide +kernel
theorem val85 : Vals d ys w85 := by decide +kernel
theorem lone85_2 : Exam d y2 w85 (vert d y2 p85 6) := ⟨0x3b00000d693a40003d00000ea1e7983040000010519277b0400000120148f57046000013b481f2204c0000157220ba20540000173ac130e060000019151501706300001af9de1ff06400001ce4de04206900001ed6f3f79076000020d005c1d078000022d10ce0d082000024d4e5289083000026e73723508e00002904e262208f00002b23e7a1609100002d46d57e40a000002f71391d20a0000031a1ce8610a8000033d8682cc0a8000036167db870b40000385e95d6f0b800003aab7d7ba0ba00003cfb939bf0c800003f51020ec0cd000041aed16570e60000440ef0bbb0e600004677f85350ec000048e7807290ed00004b5a1ed810f900004dd7c14f20f9000050587ab08110000052d9389491100000555cb7efd111000057e9d842811800005a81bd8cc11e00005d1c0021612400005fc00e6a7129000062641f339134000065082ffca13d000067b7faf3714400006a6e9d4ea14c00006d29f197815400006fe9da10215b000072ae2b3131610000757795a7616a00007846c076617300007b1b253de17b00007df4e7381183000080d47eb6218c000083b9e250e194000086a55e31f19c00008996806fc1a400008c8e1e6fa1ad00008f8cb53901b50000929225d231bc0000959e693d31bd000098b1485ec1ce00009bcaa2ff71d900009eea7abd41e10000a211d99ce1f50000a5424d8321f60000a882f11b71f80000abc80d37d2060000af158b7812140000b26a2290321f0000b5c7a9c1a2200000b92b7945d2220000bc96fd6982320000c0124e6892320000c396122c72330000c71f7ae3a2330000cab24df582330000ce5b660902330000d20cd73b42350000d638103182350000d693a4000000000000000004d0000000000000047,by decide +kernel⟩

def z43 : Profile := ⟨w86,p86,p87⟩
theorem fit43 : good d 43 z43 = true := by decide +kernel
theorem refl43 : mirror d w86 w87 = true := by decide +kernel
theorem val86 : Vals d ys w86 := by decide +kernel
theorem val87 : Vals d ys w87 := by decide +kernel

def z44 : Profile := ⟨w88,p88,p89⟩
theorem fit44 : good d 44 z44 = true := by decide +kernel
theorem refl44 : mirror d w88 w89 = true := by decide +kernel
theorem val88 : Vals d ys w88 := by decide +kernel
theorem val89 : Vals d ys w89 := by decide +kernel

def z45 : Profile := ⟨w90,p90,p91⟩
theorem fit45 : good d 45 z45 = true := by decide +kernel
theorem refl45 : mirror d w90 w91 = true := by decide +kernel
theorem val90 : Vals d ys w90 := by decide +kernel
theorem val91 : Vals d ys w91 := by decide +kernel
theorem lone91_1 : Exam d y1 w91 (vert d y1 p91 3) := ⟨0x6b49d20000000000750f3b57000000009009e95000000000ab04974900000000c5ff454200000000e0f9f33b03400000fbf4a1340380000116ef4f2d03c0000132023bbf03f000014d9dfe120460000169e913e504a0000186e1c68805300001a452b79a05300001c28b7a0f06000001e11ab9510650000200429303068000021ffacb5c069000023fed8bc8071000026065917c07c0000281d19f3e08300002a3b7721608400002c5e6b26d08c00002e84058f708f000030ac19c18096000032e18f7ee0a00000351c6f74e0a40000375ffbdee0af000039a76ad560b200003bf2ca0370b700003e493a1920ba000040a2936730bf000043021ed450c40000456c24ac00ca000047dcf3ccb0d900004a5363e3e0e000004ccecdef40e600004f4ff637e0ee000051d7164760f500005463c358a0fc000056f5d79a61030000598d3fbfe10a00005c29d7b8911100005ecb7fef01160000617215cfb11b0000641d79592123000066cda990112d00006982aebc613500006c3c7225713c00006eface99d145000071bda0b4714c0000748534268154000077526440c15b00007a250bbbc16400007cfcfe8e316a00007fda8ebcd173000082bdf934017b000085a76366e18300008896a0e2b18c00008b8beaedd19300008e882907819c0000918b4812c1a4000094953ab431ad000097a5e7ad21b500009abd115dc1be00009ddaadb991c50000a0ff3e22d1d20000a42ca084e1d80000a76344ca01e10000aaa3d2eea1ea0000adebbc30c1f20000b13c7b3a91fb0000b496bac492040000b7fa07d2020e0000bb668e11e2190000bedc7cc9f21f0000c25ba7b372270000c5e4e1cde2310000c979430192330000cd1884a0e2330000d0c35bcd02330000d4afcbfd32340000d693a40000000000000000051000000000000004a,by decide +kernel⟩

def z46 : Profile := ⟨w92,p92,p93⟩
theorem fit46 : good d 46 z46 = true := by decide +kernel
theorem refl46 : mirror d w92 w93 = true := by decide +kernel
theorem val92 : Vals d ys w92 := by decide +kernel
theorem val93 : Vals d ys w93 := by decide +kernel

def z47 : Profile := ⟨w94,p94,p95⟩
theorem fit47 : good d 47 z47 = true := by decide +kernel
theorem refl47 : mirror d w94 w95 = true := by decide +kernel
theorem val94 : Vals d ys w94 := by decide +kernel
theorem val95 : Vals d ys w95 := by decide +kernel

end WTAP.Taper.Result
