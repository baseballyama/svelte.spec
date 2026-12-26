<script>
	let { v } = $props();
</script>

<u>extra</u><svelte:head><meta name="extra" content={v('a')} /><title>extra {v('a')}</title></svelte:head>
