import QubitMeasurements.Seven.TenJPlan

/-! The literal closed-box partition. This checks the pruned branches,
the three positive prices at each surviving box, and both counts.
The signs on the surviving boxes are a separate proposition. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube.Plan
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384

def piece0 : Plan :=
(.join .w
(.join .k
(.join .r
(.join .w
.cut
(.pay 1568 1631 1666))
(.pay 1078 1125 1150))
(.join .r
(.join .w
(.join .k
(.join .r
.cut
(.pay 1559 1622 1656))
(.join .r
.cut
(.pay 1564 1627 1661)))
(.pay 1561 1625 1660))
(.pay 1100 1149 1177)))
(.join .k
(.pay 1096 1145 1173)
(.join .r
(.pay 1222 1278 1308)
(.join .w
(.pay 1021 1072 1101)
(.join .k
(.pay 957 1008 1037)
(.join .r
(.pay 985 1038 1068)
(.join .w
(.join .k
(.pay 931 985 1015)
(.join .r
(.pay 931 1000 1030)
(.join .w
(.pay 931 973 1003)
.cut)))
(.join .k
(.join .r
(.pay 902 971 1001)
.cut)
.cut))))))))

def piece1 : Plan :=
(.join .r
(.join .w
(.pay 817 868 893)
(.join .k
(.pay 817 843 868)
(.join .r
(.pay 817 896 924)
(.join .w
(.pay 817 844 872)
(.join .k
(.pay 817 833 861)
(.join .r
(.join .w
(.pay 817 857 887)
(.join .k
(.pay 817 857 882)
.cut))
(.join .w
(.join .k
(.pay 817 836 862)
.cut)
.cut)))))))
(.join .w
(.pay 712 758 785)
(.join .k
(.pay 697 743 770)
(.join .r
(.join .w
(.join .k
(.pay 747 799 819)
(.join .r
(.pay 747 799 846)
(.join .w
(.pay 747 799 828)
.cut)))
(.join .k
(.join .r
(.pay 747 791 830)
(.join .w
(.pay 747 791 811)
(.join .k
(.pay 747 791 807)
.cut)))
.cut))
(.join .w
(.join .k
(.pay 709 764 785)
.cut)
(.join .k
(.join .r
(.join .w
(.pay 702 757 795)
.cut)
.cut)
.cut))))))

def piece2 : Plan :=
(.join .r
(.join .w
(.pay 895 954 984)
(.join .k
(.pay 895 939 968)
(.join .r
(.join .w
(.pay 895 957 992)
(.join .k
(.pay 895 957 982)
(.join .r
(.pay 895 957 990)
.cut)))
(.join .w
(.join .k
(.pay 895 929 959)
(.join .r
(.pay 895 929 968)
.cut))
.cut))))
(.join .w
(.join .k
(.pay 838 888 919)
(.join .r
(.join .w
(.pay 838 908 941)
(.join .k
(.pay 838 908 936)
(.join .r
(.pay 838 908 945)
.cut)))
(.join .w
(.join .k
(.pay 838 882 912)
(.join .r
(.pay 838 882 921)
.cut))
.cut)))
(.join .k
(.join .r
(.join .w
(.pay 827 897 927)
(.join .k
(.join .r
(.pay 827 891 928)
.cut)
.cut))
(.join .w
(.join .k
(.join .r
(.pay 827 871 907)
.cut)
.cut)
.cut))
.cut)))

def piece3 : Plan :=
(.join .r
(.join .w
(.join .k
(.pay 866 917 943)
(.join .r
(.pay 866 917 964)
(.join .w
(.pay 866 917 939)
(.join .k
(.pay 866 917 932)
.cut))))
(.join .k
(.join .r
(.pay 849 914 944)
(.join .w
(.pay 849 891 921)
.cut))
(.join .r
(.join .w
(.join .k
(.pay 864 921 951)
.cut)
.cut)
.cut)))
(.join .w
(.join .k
(.join .r
(.pay 809 861 903)
(.join .w
(.pay 809 861 881)
(.join .k
(.pay 809 861 876)
.cut)))
(.join .r
(.join .w
(.join .k
(.pay 826 882 911)
.cut)
.cut)
.cut))
.cut))

def piece4 : Plan :=
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 772 826 849)
(.join .r
(.pay 772 826 873)
(.join .w
(.pay 772 826 853)
(.join .k
(.pay 772 826 851)
.cut))))
(.join .k
(.join .r
(.pay 772 820 861)
(.join .w
(.pay 772 820 842)
(.join .k
(.pay 772 820 839)
.cut)))
(.join .r
(.join .w
(.join .k
(.pay 772 841 870)
.cut)
.cut)
.cut)))
(.join .w
(.join .k
(.pay 732 782 816)
.cut)
.cut))
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 784 851 884)
(.join .k
(.join .r
(.pay 784 851 886)
.cut)
.cut))
.cut)
.cut)
.cut)
.cut))

def piece5 : Plan :=
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 852 902 963)
(.join .w
(.pay 852 902 903)
(.join .k
(.pay 852 902 895)
(.join .r
(.pay 852 902 918)
(.join .w
(.pay 852 902 895)
(.join .k
(.pay 852 902 891)
.cut))))))
piece2)
(.join .k
piece3
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 884 942 972)
.cut)
(.join .w
(.join .k
(.join .r
(.pay 859 912 949)
.cut)
.cut)
.cut))
.cut)
.cut)
.cut)))
(.join .w
piece4
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 764 829 857)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut)))

def piece6 : Plan :=
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
.cut
(.pay 1044 1085 1108))
(.join .r
.cut
(.pay 1059 1102 1126)))
(.join .k
(.join .r
.cut
(.pay 939 1130 1155))
(.join .r
.cut
(.pay 958 1130 1155))))
(.join .w
(.join .k
(.join .r
(.pay 771 803 726)
(.pay 608 635 726))
(.pay 715 748 767))
(.join .k
(.join .r
(.pay 739 771 788)
(.join .w
(.pay 600 627 645)
(.join .k
(.pay 600 627 626)
(.join .r
(.pay 600 627 683)
(.pay 600 627 623)))))
(.join .r
(.pay 707 812 833)
(.pay 707 685 705)))))
(.join .r
piece0
(.join .w
(.join .k
(.pay 759 800 822)
(.join .r
(.pay 872 919 945)
(.join .w
(.pay 750 801 831)
(.join .k
(.pay 748 801 831)
(.join .r
(.join .w
(.pay 791 844 875)
(.join .k
(.pay 791 841 873)
(.join .r
(.join .w
(.pay 791 860 892)
(.join .k
(.pay 791 860 890)
.cut))
.cut)))
.cut)))))
(.join .k
piece1
piece5))))

def piece7 : Plan :=
(.join .r
(.join .w
(.pay 688 787 809)
(.join .k
(.join .r
(.pay 688 755 804)
(.pay 688 755 750))
(.join .r
(.pay 688 785 833)
(.join .w
(.pay 688 785 789)
(.join .k
(.pay 688 785 775)
(.join .r
(.join .w
(.pay 688 785 805)
(.join .k
(.pay 688 785 798)
(.join .r
(.pay 688 785 811)
.cut)))
(.join .w
(.join .k
(.pay 688 785 780)
(.join .r
(.pay 688 785 795)
(.join .w
(.pay 688 785 786)
.cut)))
(.join .k
(.pay 688 785 778)
.cut))))))))
(.join .w
(.pay 688 682 704)
(.join .k
(.pay 688 658 678)
(.join .r
(.join .w
(.pay 688 722 746)
(.join .k
(.pay 688 709 733)
(.join .r
(.join .w
(.join .k
(.pay 688 740 760)
(.join .r
(.join .w
(.pay 688 740 776)
.cut)
.cut))
(.join .k
(.pay 688 733 759)
.cut))
(.join .w
(.join .k
(.pay 688 721 742)
.cut)
(.join .k
(.pay 688 721 741)
.cut)))))
(.join .w
(.pay 688 683 708)
(.join .k
(.pay 688 683 695)
(.join .r
(.join .w
(.pay 688 683 731)
.cut)
(.pay 688 683 715))))))))

def piece8 : Plan :=
(.join .r
(.join .w
(.join .k
(.pay 703 788 810)
(.join .r
(.pay 703 788 835)
(.join .w
(.pay 703 788 818)
.cut)))
(.join .k
(.pay 703 788 801)
.cut))
(.join .w
(.join .k
(.pay 703 745 769)
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 703 769 799)
(.join .w
(.pay 703 769 791)
.cut))
.cut)
.cut)
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 703 750 779)
.cut)
.cut)
.cut)
.cut)
.cut)))
(.join .k
(.pay 703 739 764)
.cut)))

def piece9 : Plan :=
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 655 684 713)
(.pay 675 708 713))
(.pay 644 675 692))
(.join .w
(.join .k
(.join .r
(.pay 568 606 621)
(.pay 568 557 571))
(.join .r
(.join .w
(.join .k
(.pay 568 636 647)
(.pay 568 636 665))
(.pay 568 636 650))
(.pay 568 590 607)))
(.join .k
(.pay 557 586 584)
(.pay 557 586 621))))
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 703 737 782)
(.pay 703 737 737))
piece8)
(.join .k
(.pay 703 720 743)
.cut))
(.join .w
(.join .k
(.pay 630 652 674)
(.join .r
(.join .w
(.join .k
(.pay 630 706 731)
.cut)
(.join .k
(.pay 630 703 729)
.cut))
(.join .w
(.join .k
(.pay 630 683 695)
.cut)
(.join .k
(.pay 630 683 696)
.cut))))
(.join .k
(.pay 630 647 669)
.cut))))

def piece10 : Plan :=
(.join .r
(.join .w
(.join .k
(.join .r
.cut
(.join .w
(.pay 839 875 919)
(.pay 839 875 872)))
(.join .r
.cut
(.join .w
(.pay 861 925 948)
(.pay 861 881 904))))
(.join .k
(.join .r
.cut
(.pay 818 849 809))
(.join .r
.cut
(.pay 818 864 847))))
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 697 728 756)
(.join .k
(.pay 697 728 723)
(.join .r
(.pay 697 728 777)
(.pay 697 728 718))))
(.join .w
(.pay 588 615 630)
(.join .k
(.join .r
(.pay 567 619 607)
(.pay 567 566 607))
(.join .r
(.pay 591 647 664)
(.pay 591 597 613)))))
piece7)
piece9))

def piece11 : Plan :=
(.join .w
(.join .k
(.join .r
(.pay 992 1042 1070)
(.join .w
(.join .k
(.pay 900 948 970)
(.join .r
(.pay 900 948 1008)
(.join .w
(.pay 900 948 961)
(.join .k
(.pay 900 948 938)
(.join .r
(.pay 900 948 953)
.cut)))))
(.join .k
(.pay 850 898 925)
(.join .r
(.pay 866 918 947)
.cut))))
(.join .r
(.pay 918 971 1002)
(.join .w
(.join .k
(.join .r
(.pay 918 970 1000)
(.join .w
(.join .k
(.join .r
(.pay 883 935 978)
(.join .w
(.pay 883 935 957)
.cut))
.cut)
.cut))
.cut)
.cut)))
(.join .k
(.join .r
(.pay 819 873 904)
.cut)
.cut))

def piece12 : Plan :=
(.join .k
(.join .r
(.pay 782 854 880)
(.join .w
(.pay 782 808 834)
(.join .k
(.pay 782 795 821)
(.join .r
(.join .w
(.pay 782 822 849)
(.join .k
(.pay 782 815 843)
.cut))
(.join .w
(.join .k
(.pay 782 801 825)
.cut)
.cut)))))
(.join .r
(.join .w
(.join .k
(.pay 828 875 903)
(.join .r
(.join .w
(.pay 828 894 927)
.cut)
(.join .w
(.join .k
(.pay 828 873 901)
.cut)
.cut)))
(.join .k
(.join .r
(.join .w
(.pay 812 874 906)
.cut)
.cut)
.cut))
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 778 839 869)
(.join .k
(.pay 778 839 863)
.cut))
(.join .w
(.join .k
(.pay 778 819 844)
.cut)
.cut))
.cut)
.cut)))

def piece13 : Plan :=
(.join .r
(.join .w
(.join .k
(.pay 790 832 859)
(.join .r
(.pay 790 853 881)
.cut))
(.join .k
(.join .r
(.pay 774 832 859)
(.join .w
(.join .k
(.pay 774 814 838)
.cut)
.cut))
.cut))
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 742 801 828)
(.join .k
(.pay 742 794 821)
.cut))
(.join .w
(.join .k
(.pay 742 781 803)
(.join .r
(.pay 742 781 817)
.cut))
(.join .k
(.join .r
(.pay 742 774 806)
(.join .w
(.pay 742 774 797)
.cut))
.cut)))
.cut)
.cut))

def piece14 : Plan :=
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 696 764 791)
(.join .k
(.pay 696 753 781)
(.join .r
(.join .w
(.join .k
(.pay 696 781 806)
.cut)
.cut)
.cut)))
(.join .w
(.join .k
(.pay 696 727 744)
(.pay 696 727 769))
(.join .k
(.pay 696 717 747)
.cut)))
.cut)
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 703 761 784)
.cut)
.cut)
(.join .w
(.join .k
(.pay 703 743 766)
.cut)
.cut))
.cut)
.cut)
.cut)
.cut))

def piece15 : Plan :=
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 490 501 524)
(.pay 490 524 524))
(.join .k
(.join .r
(.pay 490 530 543)
(.pay 490 475 487))
(.pay 490 528 542)))
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
.cut
(.pay 404 428 439))
(.join .k
.cut
(.pay 404 429 440)))
(.join .w
(.join .k
(.join .r
.cut
(.pay 338 366 363))
(.pay 361 379 389))
(.pay 356 373 383)))
(.pay 404 426 439))
(.join .k
(.join .r
(.join .w
(.join .k
.cut
(.pay 405 424 441))
(.pay 405 424 435))
(.pay 357 374 384))
(.pay 407 430 443))))
(.pay 502 535 553))

def piece16 : Plan :=
(.join .k
(.join .r
(.join .w
piece15
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 490 529 542)
(.pay 490 475 487))
(.pay 490 529 544))
(.join .k
(.join .r
(.pay 490 526 512)
(.pay 490 474 512))
(.pay 490 530 544)))
(.join .w
(.join .k
(.join .r
(.pay 405 415 427)
(.pay 357 415 427))
(.pay 409 415 427))
(.pay 395 415 427)))
(.pay 513 550 571)))
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 307 323 331)
(.pay 256 269 277))
(.pay 310 330 341))
(.pay 296 313 323))
(.pay 170 182 188))
(.pay 331 374 402))
(.pay 278 303 317)))
(.join .r
(.join .w
(.join .k
(.pay 594 650 685)
(.join .r
(.join .w
(.join .k
(.pay 672 734 773)
.cut)
.cut)
.cut))
(.join .k
(.join .r
(.join .w
(.pay 638 693 726)
(.join .k
(.pay 623 676 708)
.cut))
.cut)
.cut))
.cut))

def piece17 : Plan :=
(.join .r
(.join .w
piece6
(.join .k
piece10
(.join .r
piece11
(.join .w
(.join .k
(.join .r
(.join .w
piece12
(.join .k
piece13
.cut))
piece14)
.cut)
.cut))))
(.join .w
piece16
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 485 511 524)
(.pay 485 508 524))
(.pay 394 416 428))
(.pay 521 562 586))
(.join .k
(.join .r
(.pay 435 503 517)
(.pay 435 415 427))
(.join .r
(.pay 527 572 632)
(.pay 527 572 568))))
(.pay 282 308 324))
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 629 697 729)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut))))

def piece18 : Plan :=
(.join .r
(.join .w
(.join .k
(.join .r
.cut
(.pay 1577 1642 1678))
(.join .r
(.join .w
.cut
(.pay 2211 2299 2347))
(.pay 1581 1647 1683)))
(.pay 1519 1585 1621))
(.join .w
(.pay 1153 1207 1238)
(.join .k
(.join .r
(.pay 1094 1225 1256)
(.join .w
(.pay 1094 1101 1131)
(.join .k
(.pay 1094 1068 1098)
(.join .r
(.pay 1094 1091 1121)
(.join .w
(.pay 1094 1045 1075)
.cut)))))
(.join .r
(.pay 1161 1217 1249)
(.join .w
(.join .k
(.pay 1043 1097 1130)
(.join .r
(.pay 1043 1097 1160)
(.join .w
(.pay 1043 1097 1103)
.cut)))
(.join .k
(.join .r
(.join .w
(.pay 1028 1082 1127)
.cut)
.cut)
.cut))))))

def piece19 : Plan :=
(.join .w
(.join .k
(.join .r
(.pay 981 1038 1093)
(.join .w
(.pay 981 1038 1054)
(.join .k
(.pay 981 1038 1038)
(.join .r
(.pay 981 1038 1046)
(.join .w
(.pay 981 1038 1029)
.cut)))))
(.join .r
(.pay 981 1056 1086)
(.join .w
(.join .k
(.pay 981 1018 1050)
(.join .r
(.pay 981 1018 1059)
(.join .w
(.pay 981 1018 1040)
.cut)))
(.join .k
(.join .r
(.pay 981 1011 1041)
.cut)
.cut))))
(.join .k
(.join .r
(.join .w
(.pay 962 1028 1059)
.cut)
.cut)
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 962 1019 1061)
.cut)
.cut)
.cut)
.cut)))

def piece20 : Plan :=
(.join .w
(.join .k
(.join .r
(.pay 1019 1126 1156)
(.join .w
(.pay 1019 1042 1072)
(.join .k
(.pay 1019 1011 1041)
(.join .r
(.pay 1019 1026 1056)
(.join .w
(.join .k
(.pay 1019 995 1027)
(.join .r
(.pay 1019 995 1033)
.cut))
.cut)))))
(.join .r
(.join .w
(.pay 1057 1111 1174)
(.join .k
(.pay 1057 1111 1115)
(.join .r
(.pay 1057 1111 1125)
(.join .w
(.pay 1057 1111 1093)
.cut))))
piece19))
(.join .k
(.join .r
(.join .w
(.pay 989 1043 1073)
.cut)
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 938 992 1033)
.cut)
.cut)
.cut)
.cut))
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 962 1035 1065)
.cut)
.cut)
.cut)
.cut)))

def piece21 : Plan :=
(.join .k
(.join .r
(.pay 1160 1217 1248)
piece20)
(.join .r
(.join .w
(.pay 1195 1253 1285)
(.join .k
(.pay 933 985 1014)
.cut))
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 1068 1123 1153)
(.join .k
(.join .r
(.pay 995 1074 1104)
.cut)
.cut))
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 991 1059 1090)
.cut)
.cut)
.cut)
.cut))
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 1042 1128 1159)
.cut)
.cut)
.cut)
.cut))
.cut)))

def piece22 : Plan :=
(.join .k
(.join .r
(.pay 924 978 1029)
(.join .w
(.pay 924 978 993)
(.join .k
(.join .r
(.pay 924 978 994)
(.join .w
(.pay 924 978 978)
.cut))
(.join .r
(.pay 924 978 993)
(.join .w
(.join .k
(.pay 924 978 977)
.cut)
.cut)))))
(.join .r
(.join .w
(.pay 944 997 1034)
(.join .k
(.pay 944 997 1022)
(.join .r
(.pay 944 997 1030)
(.join .w
(.pay 944 997 1012)
.cut))))
(.join .w
(.join .k
(.join .r
(.pay 907 961 1002)
(.join .w
(.pay 907 961 985)
(.join .k
(.pay 907 961 980)
.cut)))
(.join .r
(.pay 907 961 1001)
.cut))
(.join .k
(.join .r
(.join .w
(.pay 896 960 994)
.cut)
.cut)
.cut))))

def piece23 : Plan :=
(.join .w
(.join .k
(.join .r
(.pay 863 934 965)
(.join .w
(.pay 863 903 934)
.cut))
(.join .r
(.join .w
(.pay 880 934 968)
(.join .k
(.join .r
(.pay 880 934 972)
.cut)
(.join .r
(.join .w
(.pay 880 934 972)
.cut)
.cut)))
.cut))
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 871 926 966)
(.join .w
(.pay 871 926 950)
.cut))
(.join .r
(.join .w
(.pay 871 926 967)
(.join .k
(.pay 871 926 963)
.cut))
.cut))
.cut)
.cut)
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 869 932 966)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut)))

def piece24 : Plan :=
(.join .k
(.join .r
(.pay 890 981 1011)
(.join .w
(.pay 890 912 943)
(.join .k
(.join .r
(.pay 890 905 951)
(.join .w
(.pay 890 905 923)
(.join .k
(.pay 890 905 920)
(.join .r
(.join .w
(.pay 890 905 929)
.cut)
.cut))))
(.join .r
(.join .w
(.pay 890 923 957)
(.join .k
(.join .r
(.pay 890 923 959)
(.join .w
(.pay 890 923 945)
.cut))
(.join .r
(.join .w
(.pay 890 923 961)
.cut)
.cut)))
(.join .w
(.join .k
(.join .r
(.pay 890 894 933)
.cut)
.cut)
.cut)))))
(.join .r
(.join .w
(.pay 941 994 1024)
piece22)
piece23))

def piece25 : Plan :=
(.join .r
(.join .w
(.join .k
(.pay 901 952 971)
(.join .r
(.pay 901 952 1029)
(.join .w
(.pay 901 952 951)
(.join .k
(.pay 901 952 952)
(.join .r
(.pay 901 952 973)
(.join .w
(.pay 901 952 940)
(.join .k
(.pay 901 952 938)
.cut)))))))
piece24)
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 777 855 884)
(.join .k
(.pay 777 855 886)
(.join .r
(.pay 777 855 905)
.cut)))
.cut)
(.join .r
(.join .w
(.join .k
(.pay 808 864 895)
(.join .r
(.pay 808 864 911)
.cut))
.cut)
.cut))
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 801 855 899)
.cut)
.cut)
.cut)
.cut)
.cut)))

def piece26 : Plan :=
(.join .k
(.join .r
(.pay 958 1011 1041)
(.join .w
(.pay 876 930 961)
(.join .k
(.join .r
(.pay 871 944 975)
.cut)
(.join .r
(.join .w
(.pay 889 943 977)
(.join .k
(.join .r
(.pay 889 943 981)
.cut)
.cut))
.cut))))
(.join .r
(.join .w
(.pay 962 1018 1048)
(.join .k
(.join .r
(.pay 962 1010 1066)
(.join .w
(.pay 962 1010 1019)
(.join .k
(.pay 962 1010 1012)
.cut)))
(.join .r
(.pay 962 1035 1065)
(.join .w
(.pay 962 986 1016)
.cut))))
(.join .w
(.join .k
(.join .r
(.pay 874 929 981)
.cut)
(.join .r
(.join .w
(.pay 874 948 981)
.cut)
.cut))
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 885 942 985)
.cut)
.cut)
.cut)
.cut)
.cut))))

def piece27 : Plan :=
(.join .w
(.join .k
(.join .r
(.pay 940 995 1049)
(.join .w
(.pay 940 995 1008)
(.join .k
(.join .r
(.pay 940 995 1010)
(.join .w
(.pay 940 995 991)
.cut))
(.join .r
(.pay 940 995 1008)
.cut))))
(.join .r
(.join .w
(.pay 940 1017 1053)
(.join .k
(.pay 940 1017 1041)
(.join .r
(.pay 940 1017 1052)
.cut)))
(.join .w
(.join .k
(.pay 940 974 1006)
.cut)
.cut)))
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 938 1000 1032)
(.join .r
(.pay 938 1000 1041)
.cut))
.cut)
.cut)
.cut))

def piece28 : Plan :=
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 906 959 1008)
(.join .w
(.pay 906 959 976)
(.join .k
(.pay 906 959 968)
(.join .r
(.pay 906 959 977)
.cut))))
(.join .r
(.join .w
(.pay 906 977 1014)
(.join .k
(.pay 906 977 1002)
(.join .r
(.pay 906 977 1010)
.cut)))
(.join .w
(.join .k
(.pay 906 946 977)
(.join .r
(.pay 906 946 985)
.cut))
.cut)))
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 902 962 993)
(.join .r
(.pay 902 962 1000)
.cut))
.cut)
.cut)
.cut))
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 856 913 944)
(.join .r
(.pay 856 913 952)
.cut))
.cut)
.cut)
.cut)
.cut))

def piece29 : Plan :=
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 920 981 1012)
(.join .r
(.pay 920 981 1020)
(.join .w
(.pay 920 981 1003)
.cut)))
(.join .k
(.join .r
(.join .w
(.pay 920 977 1011)
.cut)
.cut)
.cut))
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 889 953 986)
.cut)
.cut)
.cut)
.cut))
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 920 987 1021)
.cut)
.cut)
.cut)
.cut)
.cut))
.cut)

def piece30 : Plan :=
(.join .w
(.join .k
piece25
(.join .r
(.join .w
piece26
(.join .k
(.join .r
piece27
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 881 935 977)
.cut)
.cut)
.cut)
.cut)
.cut)
.cut))
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.pay 959 1020 1050)
.cut)
.cut)
.cut)
.cut)
.cut)))
.cut))
(.join .k
(.join .r
(.join .w
(.join .k
piece28
(.join .r
piece29
.cut))
.cut)
.cut)
.cut))

def piece31 : Plan :=
(.join .w
(.join .k
(.pay 1164 1218 1249)
(.join .r
(.pay 1164 1324 1357)
(.join .w
(.pay 1164 1146 1177)
(.join .k
(.join .r
(.pay 1164 1123 1193)
(.join .w
(.pay 1164 1123 1125)
.cut))
(.join .r
(.pay 1164 1158 1189)
.cut)))))
(.join .k
(.join .r
(.join .w
(.pay 1185 1243 1275)
(.join .k
(.join .r
(.pay 1104 1159 1231)
.cut)
(.join .r
(.pay 1126 1182 1213)
.cut)))
(.join .w
(.join .k
(.join .r
(.pay 1034 1123 1154)
.cut)
(.join .r
(.join .w
(.pay 1060 1115 1161)
.cut)
.cut))
.cut))
(.join .r
(.join .w
(.join .k
(.pay 1170 1227 1263)
(.join .r
(.pay 1170 1227 1304)
.cut))
.cut)
.cut)))

def piece32 : Plan :=
(.join .w
(.join .k
(.join .r
(.pay 1267 1326 1359)
(.join .w
(.pay 1090 1146 1177)
(.join .k
(.join .r
(.join .w
(.pay 1098 1153 1197)
.cut)
.cut)
.cut)))
(.join .r
(.join .w
(.pay 1266 1325 1376)
(.join .k
(.pay 1266 1325 1324)
(.join .r
(.pay 1266 1325 1381)
.cut)))
(.join .w
(.join .k
(.join .r
(.pay 1085 1142 1217)
.cut)
(.join .r
(.pay 1085 1183 1214)
.cut))
.cut)))
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 1152 1259 1291)
.cut)
.cut)
.cut)
.cut)
.cut))

def piece33 : Plan :=
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
.cut
(.pay 2201 2289 2337))
(.pay 1584 1651 1687))
(.join .r
(.join .w
.cut
(.pay 2188 2276 2324))
(.pay 1587 1654 1691)))
(.pay 1473 1538 1573))
piece31)
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
.cut
(.pay 2174 2262 2309))
(.pay 1589 1657 1694))
(.join .r
(.join .w
(.join .k
.cut
(.join .r
.cut
(.pay 2245 2335 2384)))
(.pay 2157 2245 2292))
(.pay 1589 1658 1695)))
(.join .k
(.join .r
(.pay 1417 1480 1692)
(.join .w
(.pay 1417 1480 1474)
(.pay 1417 1480 1262)))
(.join .r
(.pay 1528 1595 1632)
(.join .w
(.pay 1346 1407 1441)
.cut))))
piece32))

def piece34 : Plan :=
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.pay 965 1019 1050)
(.join .r
(.pay 965 1019 1077)
(.join .w
(.pay 965 1019 1024)
.cut)))
(.join .k
(.join .r
(.join .w
(.pay 978 1031 1068)
.cut)
.cut)
.cut))
.cut)
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 961 1045 1075)
.cut)
(.join .r
(.join .w
(.pay 988 1041 1076)
.cut)
.cut))
.cut)
.cut))
.cut)
.cut)
.cut)
.cut)

def piece35 : Plan :=
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
.cut
(.pay 1568 1632 1667))
(.join .r
.cut
(.pay 1573 1637 1672)))
(.pay 1546 1611 1647))
(.pay 1120 1173 1202))
piece18)
piece21)
piece30)
(.join .r
(.join .w
piece33
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 1091 1221 1253)
(.join .w
(.pay 1091 1167 1198)
.cut))
(.join .r
(.pay 1063 1116 1146)
.cut))
.cut)
.cut)
.cut))
piece34))
(.join .k
(.join .r
(.join .w
(.join .k
(.join .r
(.pay 719 769 799)
.cut)
.cut)
.cut)
.cut)
.cut))

def table : Plan :=
(.join .k
piece17
(.join .r
piece35
.cut))

theorem counts : table.tally = (378,458) := by decide +kernel

theorem pruned : table.ok start = true := by decide +kernel

def Residual : Prop := table.SignsOn start

theorem uniform (h : Residual) {a K z k r b w : ℝ} (hc : Cube a K z k r b w) :
    Triple k r b w := sound hc (initial hc) pruned h

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube.Plan
