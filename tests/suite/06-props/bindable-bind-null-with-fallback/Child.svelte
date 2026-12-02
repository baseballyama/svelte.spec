<script>
	let { value = $bindable('fallback') } = $props();
</script>

<button onclick={() => (value = 'child')}>{String(value)}</button>
