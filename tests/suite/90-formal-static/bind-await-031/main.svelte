<script>
	let value = $state('');
</script>

<input bind:value={async function () { return await value; }, (v) => { const g = async () => { await 1; }; value = v; }} />
