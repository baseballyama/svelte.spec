<script>
	let { v } = $props();
</script>

<svelte:head><svelte:element this={'noscript'} id={v('i')}><title>inner {v('t')}</title><meta name="inner" content={v('m')} /></svelte:element></svelte:head>
