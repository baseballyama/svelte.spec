<script>
	let on = $state(true);
	let off = $state(false);
</script>

t<svelte:element this={'div'} class="a"><svelte:element this={'p'} class="b">t</svelte:element>{#if on}<p>t</p>{#key on}t{/key}{/if}<div class="b">{#if off}t{/if}<svelte:element this={'p'}>t</svelte:element></div></svelte:element><svelte:element this={'section'}><svelte:element this={null}>t</svelte:element><b class="b">t</b></svelte:element><i class="probe"></i>

<style>
	.a + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
