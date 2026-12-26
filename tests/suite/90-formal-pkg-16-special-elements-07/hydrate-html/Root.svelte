<script>
	let { v } = $props();
</script>

<svelte:head><meta name="first" content={v('a')} />{@html v('h')}<meta name="last" content={v('a')} /></svelte:head>
