<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:window bind:innerText={v} />
