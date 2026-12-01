<script>
	let files = $state();
</script>

<input type="file" bind:files />
<output>{files === undefined ? 'undefined' : files.length}</output>
