<script>
	let obj = $state({ a: "" });
</script>

<input bind:value={() => obj.a, async (v) => { await 1; obj.a = v; }} />
