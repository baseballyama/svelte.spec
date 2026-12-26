<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<Inner {v} /><svelte:head><title>outer {v('o')}</title><svelte:element this={'noscript'}><title>element {v('e')}</title><meta name="outer" content={v('m')} /></svelte:element></svelte:head>
