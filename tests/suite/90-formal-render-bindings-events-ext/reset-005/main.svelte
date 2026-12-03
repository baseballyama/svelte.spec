<script>
	let v0 = $state("a");
	let v1 = $state(["a"]);
	let v2 = $state("init");
	let v3 = $state(3);
</script>

<form onreset={(e) => e.preventDefault()}>
	<input type="radio" bind:group={v0} value="a" /><input type="radio" bind:group={v0} value="b" />
	<input type="checkbox" bind:group={v1} value="a" /><input type="checkbox" bind:group={v1} value="b" />
	<input bind:value={v2} defaultValue="d" />
	<input type="number" bind:value={v3} defaultValue="5" />
</form>
<output>{JSON.stringify([v0, v1, v2, v3])}</output>
