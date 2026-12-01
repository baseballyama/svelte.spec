<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value = value + 1)}>{value}</button>
