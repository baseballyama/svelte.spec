<script>
	let { value = 'fallback' } = $props();
</script>

<p>{typeof value}:{String(value)}</p>
