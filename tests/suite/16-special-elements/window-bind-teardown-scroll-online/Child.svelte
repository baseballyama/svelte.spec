<script>
	let { y = $bindable(), x = $bindable(), online = $bindable() } = $props();
</script>

<svelte:window bind:scrollY={y} bind:scrollX={x} bind:online />
