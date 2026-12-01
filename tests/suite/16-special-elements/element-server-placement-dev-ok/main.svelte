<script>
	let outer = $state('div');
	let inner = $state('p');
</script>

<svelte:element this={outer}><svelte:element this={inner}>x</svelte:element></svelte:element>
