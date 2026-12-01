<script>
	let outer = $state('p');
	let inner = $state('div');
</script>

<svelte:element this={outer}><svelte:element this={inner}>x</svelte:element></svelte:element>
