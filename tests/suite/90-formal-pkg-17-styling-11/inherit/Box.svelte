<script>
	let { p, children } = $props();
</script>
<section><b style="color: var(--c, blue)">{p}</b>{@render children?.()}</section>
