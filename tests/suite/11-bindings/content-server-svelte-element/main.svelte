<script>
	let text = $state('a & b');
	let html = $state('<b>bold</b>');
	let tag = $state('section');
</script>

<svelte:element this={tag} contenteditable="true" bind:textContent={text}>child</svelte:element>
<svelte:element this={tag} contenteditable="true" bind:innerHTML={html}></svelte:element>
