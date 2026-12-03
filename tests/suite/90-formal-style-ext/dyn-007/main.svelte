<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#each [1,2] as _}{#each [1,2] as _}<span>t</span>t{:else}<svelte:element this={null} class="b">t</svelte:element>{/each}{/each}{/each}<b class="a">t</b><b>t</b><i class="probe"></i>

<style>
	span + span ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
