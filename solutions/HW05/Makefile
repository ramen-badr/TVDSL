SPIN ?= $(HOME)/bin/spin
CC   ?= cc

MODELS = peterson.pml peterson_bug.pml
PROPS  = mutex crit0_requires_flag0 crit1_requires_flag1 no_starve0 no_starve1
FAIR   = no_starve0 no_starve1

verify:
	@for m in $(MODELS); do \
	  echo "== $$m =="; \
	  $(SPIN) -a $$m && $(CC) -o pan pan.c; \
	  for p in $(PROPS); do \
	    opt=""; case " $(FAIR) " in *" $$p "*) opt=-f;; esac; \
	    if ./pan -a $$opt -N $$p 2>&1 | grep -qE "assertion violated|acceptance cycle|errors: [1-9]"; \
	    then echo "  $$p: НАРУШЕНО"; else echo "  $$p: выполняется"; fi; \
	  done; \
	done

trace_mutex:
	$(SPIN) -a peterson_bug.pml && $(CC) -o pan pan.c
	./pan -a -N mutex
	$(SPIN) -t -p peterson_bug.pml

clean:
	rm -f pan pan.* _spin_nvr.tmp *.trail
