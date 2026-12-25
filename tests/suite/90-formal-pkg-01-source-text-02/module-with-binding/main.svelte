<script module>
	await 1;
	const f = async () => await 1;
</script>

<script>
	let v = $state(1);
</script>

<input bind:value={() => v, (x) => (v = x)} />
