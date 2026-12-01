<script>
	let n = $state('a');
	const d = $derived(n.toUpperCase());
</script>

<input bind:value={d} />
