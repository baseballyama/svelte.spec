<script>
	let v0 = $state(["a"]);
	let v1 = $state("a");
	let v2 = $state(3);
	let v3 = $state("init");
</script>

<form>
	<input type="checkbox" bind:group={v0} value="a" /><input type="checkbox" bind:group={v0} value="b" />
	<input type="radio" bind:group={v1} value="a" /><input type="radio" bind:group={v1} value="b" />
	<input type="number" bind:value={v2} defaultValue="0" />
	<input bind:value={v3} defaultValue="hello" />
</form>
<output>{JSON.stringify([v0, v1, v2, v3])}</output>
