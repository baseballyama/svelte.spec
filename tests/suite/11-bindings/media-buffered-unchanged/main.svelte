<script>
	let buffered = $state();
	$effect(() => {
		console.log(JSON.stringify(buffered));
	});
</script>

<video bind:buffered></video>
