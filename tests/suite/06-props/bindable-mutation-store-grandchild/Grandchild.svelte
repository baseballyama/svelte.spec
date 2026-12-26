<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value.n = 2)}>{value.n}</button>
