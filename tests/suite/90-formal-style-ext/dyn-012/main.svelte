<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}t{#if on}<section>t</section><svelte:element this={'section'} class="b"><div class="b">t</div></svelte:element>{:else}<svelte:element this={'section'} class="b">t</svelte:element><section class="b">t<section class="a">t</section></section>{/if}{/key}<svelte:element this={'span'}>t</svelte:element><span class="a">t</span><p>t</p><i class="probe"></i>

<style>
	span + section + .b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
