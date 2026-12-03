<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b>t</b><svelte:element this={null}>t</svelte:element><svelte:element this={'p'}>t</svelte:element>{#if off}{#key on}<b class="a">t</b>{/key}{#if on}{#key on}t{/key}<p class="b">t</p>{/if}{:else}t{/if}<i class="probe"></i>

<style>
	p ~ b ~ p {
		border-top-style: dotted;
	}
	b + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
