<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b><b>t</b></b><section>t</section><p id="y"><span class="a"><em>t</em><em class="a">t</em><b class="c">t</b></span><b class="a b">t</b>{#if on}<span class="a">t</span>{:else}<span class="a">t</span>{/if}</p><i class="probe"></i>

<style>
	p > em:not(section), em:has(b, .a) {
		border-top-style: dotted;
	}
	#x:is(.c) {
		border-right-style: dotted;
	}
	.c .c:has(b) {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
