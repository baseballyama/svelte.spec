<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div class="c">t</div><svelte:element this={'b'} class="a">{#each [1] as _}<span class="a">t</span>{:else}<em>t</em>{/each}<b>t</b></svelte:element>{/each}<svelte:element this={'section'}>t</svelte:element><i class="probe"></i>

<style>
	span > .c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
