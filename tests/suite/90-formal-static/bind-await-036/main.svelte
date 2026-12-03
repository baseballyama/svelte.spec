<script>
	let value = $state('');
</script>

<input bind:value={() => { const g = async () => await value; return value; }, async function (v) { await 1; value = v; }} />
