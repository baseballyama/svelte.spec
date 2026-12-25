<script>
	let { p, children } = $props();
</script>
<in-A a={p}>{@render children?.()}</in-A>{p}
