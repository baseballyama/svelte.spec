<script>
	let c = $state(true);
	let g = $state(['x']);
</script>

<form>
	<input type="checkbox" bind:checked={c} bind:group={g} value="x" />
</form>
<output>{JSON.stringify([c, g])}</output>
