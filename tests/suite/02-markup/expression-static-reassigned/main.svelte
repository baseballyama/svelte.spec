<svelte:options runes />

<script>
	let m = 1;
</script>

<button onclick={() => (m = 5)}>set</button>
<p>{m}</p>
