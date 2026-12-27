<script>
	let { p, children } = $props();
</script>
<b style="color: var(--c, blue)">{p}</b><i>{@render children?.()}</i>
