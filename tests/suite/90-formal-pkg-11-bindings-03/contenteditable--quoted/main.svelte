<script>
	let v = $state();
</script>

<svelte:element this="p" contenteditable="{true}" bind:innerText={v} />
