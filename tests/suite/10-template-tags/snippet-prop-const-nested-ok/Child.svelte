<script>
	let { children, prop } = $props();
</script>

<p>{@render children?.()}|{@render prop?.()}</p>
