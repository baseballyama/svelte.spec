<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}{#each [1,2] as _}<svelte:element this={'p'}>t</svelte:element>{/each}{/if}{#if on}<b class="a">t</b><span class="a">t</span>{/if}<i class="probe"></i>

<style>
	b + .a {
		border-top-style: dotted;
	}
	b ~ b ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
