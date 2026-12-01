<script>
	let one = $state('a');
	let many = $state(['a']);
</script>

<form>
	<input type="radio" bind:group={one} value="a" />
	<input type="radio" bind:group={one} value="b" />
	<input type="checkbox" bind:group={many} value="a" />
	<input type="checkbox" bind:group={many} value="b" />
</form>
<output>{JSON.stringify(one)} {JSON.stringify(many)}</output>
