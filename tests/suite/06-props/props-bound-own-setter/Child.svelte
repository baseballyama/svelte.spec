<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value = 5)}>{value}</button>
