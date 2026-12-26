<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<Inner {v} />{#if v('more')}<Inner {v} />{/if}<p>{v('a')}</p><svelte:head><meta name="root" content={v('a')} />{#if v('c')}<title>t {v('a')}</title><meta name="if" content={v('a')} />{/if}</svelte:head>
