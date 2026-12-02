<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value += 1)}>{value}</button>
