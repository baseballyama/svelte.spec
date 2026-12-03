<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<section><p class="c" id="y">t</p><span>t</span><em class="a">t</em></section><span>t</span>{/if}<i class="probe"></i>

<style>
	.c section:has(*.a, .b), .a:where(em.b, #y em) {
		border-top-style: dotted;
	}
	#y > .c:is(em, b), .b b.a:has(em, span) {
		border-right-style: dotted;
	}
	p:not(b > p), b:is(* > *.b, div.a) {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
