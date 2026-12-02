<script>
	let { obj = $bindable() } = $props();
</script>

<input class="prop" bind:value={obj.name} />
