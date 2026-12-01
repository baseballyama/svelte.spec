<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value = 'local')}>{value}</button>
