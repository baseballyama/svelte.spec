<script>
	let v0 = $state(false);
	let v1 = $state("a");
</script>

<form>
	<input type="checkbox" bind:checked={v0} defaultChecked={true} />
	<input type="radio" bind:group={v1} value="a" /><input type="radio" bind:group={v1} value="b" />
</form>
<output>{JSON.stringify([v0, v1])}</output>
