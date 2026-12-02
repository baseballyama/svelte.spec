<script>
	let { y = $bindable() } = $props();
</script>

<svelte:window bind:scrollY={y} />
