<script>
	let value = $state('');
</script>

<input bind:value={async function () { return await value; }, (v) => (value = v)} />
