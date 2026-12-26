<script>
	let { v } = $props();
</script>

<b>{v('a')}</b><svelte:head><meta name="item" content={v('a')} /></svelte:head>
