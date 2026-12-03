<script>
	let v0 = $state(false);
	let v1 = $state("init");
	let v2 = $state(3);
</script>

<form>
	<input type="checkbox" bind:checked={v0} defaultChecked={true} />
	<input bind:value={v1} defaultValue="hello" />
	<input type="number" bind:value={v2} defaultValue="5" />
</form>
<output>{JSON.stringify([v0, v1, v2])}</output>
