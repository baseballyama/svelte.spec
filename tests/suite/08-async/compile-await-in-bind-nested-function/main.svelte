<script>
	let value = $state('');
</script>

<input bind:value={() => value, (v) => {
	async function save() {
		await Promise.resolve();
		value = v;
	}
	save();
}} />
