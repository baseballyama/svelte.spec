<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={null} class="b">t</svelte:element><section class="b"><section>{#if off}<span class="a">t</span>{:else}<b class="b">t</b>{/if}<span class="a">t</span><svelte:element this={'section'} class="a">t</svelte:element></section><span class="b">t</span>{#each [1] as _}{#if on}t{/if}<p>t</p>{:else}{#each [1,2] as _}<b class="b">t</b>{/each}{/each}</section>{#each [1,2] as _}{#each [1,2] as _}t{#each [] as _}t<span>t</span>{/each}{/each}<span class="b">t</span>{/each}<i class="probe"></i>

<style>
	.b + span + .b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
