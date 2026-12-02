<script>
	let value = $state('');
</script>

<input bind:value={async () => await Promise.resolve(value), (v) => (value = v)} />
