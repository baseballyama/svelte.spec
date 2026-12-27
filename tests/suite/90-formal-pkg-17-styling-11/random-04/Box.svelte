<script>
	let { p, children } = $props();
</script>
<p title={p}>{p}</p>{@render children?.()}
