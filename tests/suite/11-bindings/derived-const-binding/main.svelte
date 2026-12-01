<script>
	let n = $state(1);
	const d = $derived(n * 2);
</script>

<input bind:value={d} />
