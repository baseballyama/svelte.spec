<script>
	let { v } = $props();
</script>

<p>second</p><svelte:head><title>second {v('b')}</title><meta name="second" content={v('b')} /></svelte:head>
