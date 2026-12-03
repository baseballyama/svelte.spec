<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div><em class="a c">t</em></div>{:else}<b class="b">t</b>{/each}<p class="c">t</p><i class="probe"></i>

<style>
	#x:has(#x) {
		border-top-style: dotted;
	}
	#x .c:is(#x > .b) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
