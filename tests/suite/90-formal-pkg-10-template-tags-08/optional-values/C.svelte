<script>
	let { f, children } = $props();
</script>

<p>{@render f?.(4)}{@render children?.()}</p>
