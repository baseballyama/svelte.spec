<script>
	let { v } = $props();
</script>

<i>{v('a')}</i><svelte:head><meta name="inner" content={v('a')} /></svelte:head>
