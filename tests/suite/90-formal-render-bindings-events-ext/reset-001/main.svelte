<script>
	let v0 = $state("init");
	let v1 = $state(false);
	let v2 = $state("a");
	let v3 = $state(3);
</script>

<form>
	<input bind:value={v0} defaultValue="d" />
	<input type="checkbox" bind:checked={v1} defaultChecked={true} />
	<input type="radio" bind:group={v2} value="a" /><input type="radio" bind:group={v2} value="b" />
	<input type="number" bind:value={v3} defaultValue="5" />
</form>
<output>{JSON.stringify([v0, v1, v2, v3])}</output>
