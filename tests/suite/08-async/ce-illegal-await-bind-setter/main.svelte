<script>
	let value = $state(1);
</script>

<input bind:value={() => value, async (v) => {
	await Promise.resolve();
	value = v;
}} />
