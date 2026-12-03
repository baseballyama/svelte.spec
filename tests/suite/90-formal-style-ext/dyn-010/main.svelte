<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="b">t</p>{#key on}<p class="a">t</p><section class="a">{#each [1] as _}t{/each}t<svelte:element this={'section'}>tt</svelte:element></section>{/key}<svelte:element this={null}>t</svelte:element><i class="probe"></i>

<style>
	p + p + .a {
		border-top-style: dotted;
	}
	.a + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
