<script>
	let { group = $bindable(), value } = $props();
</script>

<input type="radio" bind:group {value} />
