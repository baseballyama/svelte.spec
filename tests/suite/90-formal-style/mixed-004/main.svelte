<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<svelte:element this={'em'}>{#if on}<b class="c">t</b><b class="c a" id="y">t</b>{:else}<svelte:element this={'span'} class="a c">t</svelte:element><em class="b c">t</em>{/if}</svelte:element>{:else}<em><span class="a"><b>t</b><b class="b">t</b></span></em>{/each}<b class="c">{#key on}<em>t</em>{/key}<em>t</em>{#if off}<b>t</b>{/if}</b><i class="probe"></i>

<style>
	.a ~ #x {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
