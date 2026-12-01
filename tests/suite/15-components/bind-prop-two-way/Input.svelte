<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value += 1)}>child {value}</button>
