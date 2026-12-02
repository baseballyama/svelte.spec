<script>
	export let tag = 'section';
	export let items = [1, 2];

	function boom() {
		throw new Error('evaluated');
	}
</script>

<svelte:element this={tag} transition:boom={boom()}>
	<p in:x.y.z></p>
	{#each items as item (item)}
		<svelte:element this="li" animate:boom={boom()} out:boom|global>{item}</svelte:element>
	{/each}
</svelte:element>
