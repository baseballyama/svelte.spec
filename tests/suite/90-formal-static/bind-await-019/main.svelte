<script>
	let value = $state('');
</script>

<input bind:value={(async () => await value), async (v) => { await 1; value = v; }} />
