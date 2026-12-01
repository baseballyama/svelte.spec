<script>
	let value = $state("");
	let obj = $state({ a: { b: "" } });
</script>

<input type="checkbox" bind:group={() => value, (v) => (value = v)} />
