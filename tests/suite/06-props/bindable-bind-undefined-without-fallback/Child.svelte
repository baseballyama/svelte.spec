<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value = 'set')}>{String(value)}</button>
