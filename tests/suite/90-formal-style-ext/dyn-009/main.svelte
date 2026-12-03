<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section>{#each [] as _}{#if off}<svelte:element this={'section'}>t</svelte:element>{:else}{#each [] as _}t{/each}{/if}<svelte:element this={null} class="a">t</svelte:element>{/each}<svelte:element this={'b'}>t</svelte:element><i class="probe"></i>

<style>
	section ~ b ~ section {
		border-top-style: dotted;
	}
	section ~ section ~ section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
