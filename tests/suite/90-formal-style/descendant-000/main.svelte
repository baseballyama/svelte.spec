<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<p class="a b">t</p>{/each}{#each [1] as _}{#each [1] as _}<p>t</p>{:else}<svelte:element this={'div'} class="b a">t</svelte:element>{/each}{/each}<i class="probe"></i>

<style>
	.c > .c {
		border-top-style: dotted;
	}
	section#y {
		border-right-style: dotted;
	}
	.b #y .a, .a b > section {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
