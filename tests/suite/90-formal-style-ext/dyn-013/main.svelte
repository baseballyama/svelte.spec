<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={'section'} class="a">t</svelte:element><b class="a">t</b>{#if on}t<b class="a">t</b>{:else}<span class="b">t</span><p class="b">t</p>{/if}{#each [] as _}<p class="a">t</p>{:else}<p class="a">t</p>{/each}<i class="probe"></i>

<style>
	section + b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
