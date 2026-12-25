<script>
	let { kids, children } = $props();
</script>{#each kids as k}<u>{k}</u>{/each}{@render children?.()}