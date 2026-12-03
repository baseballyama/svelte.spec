<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p>{#key on}<section class="a">{#each [1,2] as _}<svelte:element this={'section'}>t</svelte:element>t{/each}</section>{#if off}<span class="a">t</span>{#if off}t{:else}<section>t</section><svelte:element this={'section'} class="b">t</svelte:element>{/if}{/if}{/key}<b class="b">t</b>{#if on}<span>t</span>{:else}{#each [1] as _}{#if off}<svelte:element this={'b'} class="a">t</svelte:element>{/if}{/each}{/if}<i class="probe"></i>

<style>
	section + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
