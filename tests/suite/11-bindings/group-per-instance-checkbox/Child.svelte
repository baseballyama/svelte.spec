<script>
	let { group = $bindable(), value } = $props();
</script>

<input type="checkbox" bind:group {value} />
