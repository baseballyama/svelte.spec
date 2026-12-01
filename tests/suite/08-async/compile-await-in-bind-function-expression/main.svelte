<script>
	let value = $state('');
</script>

<input bind:value={async function () { return await value; }, async function (v) { await Promise.resolve(); value = v; }} />
