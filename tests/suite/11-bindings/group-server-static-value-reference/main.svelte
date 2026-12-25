<script>
	let many = $state(['a&b']);
	let one = $state('a&b');
</script>

<input type="checkbox" bind:group={many} value="a&b" />
<input type="radio" bind:group={one} value="a&b" />
