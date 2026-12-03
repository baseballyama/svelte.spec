<script>
	let n = $state('abc');
	const { length } = $derived(n);
</script>

<input type="number" bind:value={length} />
