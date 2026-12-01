<svelte:options runes />

<script>
	let count = 0;
</script>

<button onclick={() => console.log(++count)}>log</button>
