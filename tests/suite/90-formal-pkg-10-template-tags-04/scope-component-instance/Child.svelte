<script>
	let { t, b, children } = $props();
</script>

<p title={t}>{@render b?.()}{@render children?.()}</p>
