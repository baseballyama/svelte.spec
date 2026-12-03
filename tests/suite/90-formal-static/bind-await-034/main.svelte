<script>
	let value = $state('');
</script>

<input bind:value={() => { const g = async () => await value; return value; }, async (v) => { await 1; value = v; }} />
