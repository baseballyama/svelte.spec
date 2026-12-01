<script>
	let value = $state("");
	let obj = $state({ a: { b: "" } });
</script>

<input bind:value={() => value, async (v) => { await 1; value = v; }} />
