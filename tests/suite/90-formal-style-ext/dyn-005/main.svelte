<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#if off}<svelte:element this={'div'} class="b">ttt</svelte:element><svelte:element this={null}><svelte:element this={null} class="a">t</svelte:element>t<svelte:element this={'b'} class="b">t</svelte:element></svelte:element>{:else}<span class="a">t</span>{#each [1] as _}<p class="a">t</p>{:else}t{/each}{/if}{/each}{#if on}t{/if}<section>t</section><div>{#each [] as _}{#key on}<svelte:element this={'span'}>t</svelte:element><section class="b">t</section>{/key}{#each [1,2] as _}t{:else}<svelte:element this={null}>t</svelte:element>{/each}{/each}<svelte:element this={'span'} class="a">t</svelte:element>{#each [1,2] as _}<b class="a">t</b><svelte:element this={'p'} class="b">t</svelte:element>{/each}</div><i class="probe"></i>

<style>
	p + b + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
