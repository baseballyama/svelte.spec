<script>
	let v0 = $state(false);
	let v1 = $state("init");
	let v2 = $state(["a"]);
	let v3 = $state(3);
	let v4 = $state("a");
</script>

<form onreset={(e) => e.preventDefault()}>
	<input type="checkbox" bind:checked={v0} defaultChecked={true} />
	<input bind:value={v1} defaultValue="d" />
	<input type="checkbox" bind:group={v2} value="a" /><input type="checkbox" bind:group={v2} value="b" />
	<input type="number" bind:value={v3} defaultValue="0" />
	<input type="radio" bind:group={v4} value="a" /><input type="radio" bind:group={v4} value="b" />
</form>
<output>{JSON.stringify([v0, v1, v2, v3, v4])}</output>
