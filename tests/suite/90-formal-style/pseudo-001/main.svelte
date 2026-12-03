<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<p class="c a"><em>t</em><em>t</em><em class="a c">t</em></p>{/key}<span class="b c">t</span>{#each [] as _}{#if on}<span class="a">t</span><span>t</span>{:else}<em>t</em><em>t</em>{/if}<div class="b"><p>t</p><span>t</span></div>{/each}<i class="probe"></i>

<style>
	.b #x:has(> .c) {
		border-top-style: dotted;
	}
	.a div:has(#x, .b) {
		border-right-style: dotted;
	}
	em > .b:not(#x, p) {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
