<script>
	let value = $state('a');
	let checked = $state(false);
</script>

<input bind:value />
<input type="checkbox" bind:checked />
<output>{value} {checked}</output>
