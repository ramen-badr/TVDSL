funnyc: ../HW01/dfa.h
	go build -o funnyc .

test: funnyc
	go test ./...

../HW01/dfa.h: ../HW01/hw01
	cd ../HW01 && ./hw01 > /dev/null

../HW01/hw01: ../HW01/hw01.c
	$(MAKE) -C ../HW01 hw01

.PHONY: test
