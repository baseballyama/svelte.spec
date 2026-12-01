<script>
	let files = $state();
</script>

<form>
	<input type="file" bind:files />
</form>
<output>{String(files?.length)}</output>
