<script>
	let text = $state('');
</script>

<svelte:body contenteditable="true" bind:textContent={text} />
