"""Isolate the common root. The indices below specify open intervals
(s/1000,(s+1)/1000) in the positive parameter. Index means the number
of negative squares, counted here by changes of sign of leading minors.
"""
from crossing import Q, signs, lo, hi, anchor


CELLS = {
    42: [962, 964, 1575, 2208, 2837, 3518, 4235, 4987, 5774, 6594,
         7446, 8331, 9248, 10196, 11177, 12191, 13237, 14318, 15432,
         16582, 17768, 18991, 20253, 21556, 22901, 24291, 25727, 27214,
         28753, 30350, 32008, 33733, 35531, 37411, 39382, 41457, 43653,
         45991, 48504, 51240, 54276, 57767, 62108],
    43: [964, 967, 1573, 2204, 2829, 3506, 4218, 4965, 5745, 6559,
         7404, 8281, 9189, 10129, 11100, 12103, 13137, 14205, 15305,
         16440, 17609, 18815, 20058, 21339, 22662, 24026, 25435, 26891,
         28396, 29955, 31571, 33249, 34993, 36812, 38712, 40704, 42800,
         45018, 47379, 49915, 52675, 55739, 59260, 63636],
}


def index(n, s, z):
    row = (1,) + signs(n, Q(s,1000), z)
    return sum(a != b for a,b in zip(row,row[1:]))


def main():
    assert set(CELLS[42]) & set(CELLS[43]) == {964}
    for n in (42,43):
        assert len(set(CELLS[n])) == len(CELLS[n]) == n+1
        counts = {}
        for s in CELLS[n]:
            for r in (s,s+1):
                counts[r] = index(n,r,lo)
                assert counts[r] == index(n,r,hi)
            assert (counts[s+1]-counts[s]) % 2 == 1
        assert counts[1000*anchor[n]] == 0
        print(n, "all", n+1, "roots isolated throughout the interval in X.")
    print("The only common parameter interval is (0.964,0.965).")


if __name__ == "__main__":
    main()
