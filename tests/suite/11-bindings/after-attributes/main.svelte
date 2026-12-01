<script>
	let attrs = $state({ type: 'number' });
	let value = $state(1);
</script>

<input {...attrs} bind:value />
<output>{typeof value}</output>
