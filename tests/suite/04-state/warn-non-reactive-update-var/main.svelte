<svelte:options runes />

<script>
	var count = 0;
</script>

<button onclick={() => count++}>{count}</button>
