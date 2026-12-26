<script>
	let { v } = $props();
</script>

<svelte:head><title>outer {v('o')}</title><svelte:element this={'noscript'}><title>element {v('e')}</title><meta name="in" content={v('m')} /></svelte:element></svelte:head>
