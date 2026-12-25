<script>
	let { t, b, children } = $props();
</script>

<div title={t}>{@render b?.()}{@render children?.()}</div>
