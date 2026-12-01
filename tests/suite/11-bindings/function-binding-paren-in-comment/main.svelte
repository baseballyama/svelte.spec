<script>
	let value = $state("");
	let obj = $state({ a: { b: "" } });
</script>

<input bind:value={/* ( */ () => value, (v) => (value = v)} />
