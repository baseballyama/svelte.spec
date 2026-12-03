<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="b">t</p>{#each [1,2] as _}{#each [1] as _}{#key on}<span class="a">t</span>{/key}{/each}{:else}{#key on}<svelte:element this={null}>t</svelte:element>t{/key}{/each}<svelte:element this={'section'}><span>t</span>{#each [1] as _}<svelte:element this={'p'} class="b">t</svelte:element><b class="b">t</b>{/each}{#each [1] as _}<div class="a">t</div><b>t</b>{/each}</svelte:element><b class="b">t</b><i class="probe"></i>

<style>
	b + .b ~ .b {
		border-top-style: dotted;
	}
	.b ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
