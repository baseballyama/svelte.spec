<script>
	let value = $state("");
	let obj = $state({ a: { b: "" } });
</script>

<input bind:value={obj.a[await Promise.resolve("b")]} />
