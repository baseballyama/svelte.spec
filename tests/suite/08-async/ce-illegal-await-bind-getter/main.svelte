<script>
	let value = $state(1);
</script>

<input bind:value={async () => await value, (v) => (value = v)} />
