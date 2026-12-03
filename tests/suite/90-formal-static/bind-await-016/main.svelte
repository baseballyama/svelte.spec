<script>
	let value = $state('');
</script>

<input bind:value={(async () => await value), (v) => (value = v)} />
