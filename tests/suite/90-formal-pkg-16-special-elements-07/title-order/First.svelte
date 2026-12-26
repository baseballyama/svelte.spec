<script>
	let { v } = $props();
</script>

<svelte:head><meta name="first" content={v('a')} /><title>first {v('a')}</title></svelte:head>
