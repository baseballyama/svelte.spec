<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<span><svelte:element this={'span'} class="c a">t</svelte:element>{#if on}<svelte:element this={'span'} class="b a">t</svelte:element>{:else}<span>t</span>{/if}</span>{/key}<i class="probe"></i>

<style>
	#y > span.c > b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
