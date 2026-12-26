<script>
	let { v } = $props();
</script>

<u>{v('a')}</u><svelte:head>{#each v('l') as k (k)}<meta name="lost" content={k} />{/each}<meta name="end" content={v('a')} /></svelte:head>
