<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value = 'from child')}>{value}</button>
