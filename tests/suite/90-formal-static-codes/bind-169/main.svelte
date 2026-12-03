<script>
	let { x } = $props();
	let v = $state();
</script>

<input type="file" bind:innerHTML={v}>
