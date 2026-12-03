<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<svelte:element this={null}>t</svelte:element>{/if}<svelte:element this={'b'}>t</svelte:element>{#each [] as _}<span class="b">t</span><p>t</p>{:else}<section class="a"><svelte:element this={'span'}>t</svelte:element></section>{/each}<i class="probe"></i>

<style>
	.a ~ .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
