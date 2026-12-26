<script>
	let { v } = $props();
</script>

<svelte:head><title>outer {v('a')}</title>{#if v('c')}<title>block {v('b')}</title><meta name="in" content={v('b')} />{/if}<title>last {v('d')}</title><meta name="after" content={v('a')} /></svelte:head>
