<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div><div><svelte:element this={'div'} class="c b">t</svelte:element><b class="c">t</b></div></div>{:else}<section><section class="b">t</section></section>{/each}<i class="probe"></i>

<style>
	#y {
		border-top-style: dotted;
	}
	.a + .c > .a, span.b ~ div.a ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
