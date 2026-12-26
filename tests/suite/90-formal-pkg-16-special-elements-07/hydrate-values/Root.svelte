<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<Inner {v} /><p title={v('b')}>{v('a')}-{v('b')}</p><Inner {v} /><svelte:head><meta name="root" content={v('b')} /><title>t {v('a')}</title><link rel="x" title={v('a')} /></svelte:head>
