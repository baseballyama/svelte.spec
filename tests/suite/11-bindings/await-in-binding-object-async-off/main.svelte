<script>
	let object = $state(Promise.resolve({ x: '' }));
</script>

<input bind:value={(await object).x} />
