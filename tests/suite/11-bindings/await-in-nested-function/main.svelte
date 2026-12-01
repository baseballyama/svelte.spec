<script>
	let value = $state("");
	let obj = $state({ a: { b: "" } });
</script>

<input bind:value={() => value, (v) => { const f = async () => { await 1; }; value = v; }} />
