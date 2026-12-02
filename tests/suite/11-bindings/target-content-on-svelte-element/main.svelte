<script>
	let tag = $state('div');
	let text = $state('');
</script>

<svelte:element this={tag} contenteditable bind:textContent={text}></svelte:element>
