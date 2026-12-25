<script>
	let v = $state('<b>x<\/b>');
	let n = $state(null);
	let tag = $state('section');
</script>

<svelte:element this={tag} bind:textContent={v} contenteditable="true">child</svelte:element>
<svelte:element this={tag} bind:textContent={n} contenteditable="true">child</svelte:element>
<svelte:element this={tag} bind:innerText={v} contenteditable="true">child</svelte:element>
<svelte:element this={tag} bind:innerText={n} contenteditable="true">child</svelte:element>
<svelte:element this={tag} bind:innerHTML={v} contenteditable="true">child</svelte:element>
<svelte:element this={tag} bind:innerHTML={n} contenteditable="true">child</svelte:element>
