<script>
	let value = '';
</script>

<input bind:value={async () => await value, (v) => (value = v)} />
