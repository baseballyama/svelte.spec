<script>
	let { x } = $props();
	let v = $state();
</script>

<select bind:innerHTML={v}></select>
