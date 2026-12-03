<script>
	let value = $state('');
</script>

<input bind:value={() => value, async function (v) { await 1; value = v; }} />
