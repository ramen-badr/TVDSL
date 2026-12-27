funnyc: funnyc.c ../HW01/dfa.h
	cc -std=gnu99 -O2 -Wall -Wextra -DFUNNY_LIB -I../HW01 -o funnyc funnyc.c

test: funnyc
	./funnyc test

../HW01/dfa.h: ../HW01/hw01
	cd ../HW01 && ./hw01 > /dev/null

../HW01/hw01: ../HW01/hw01.c
	$(MAKE) -C ../HW01 hw01

.PHONY: test
