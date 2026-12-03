<script>
	let value = $state('');
</script>

<input bind:value={() => value, async (v) => { await 1; value = v; }} />
