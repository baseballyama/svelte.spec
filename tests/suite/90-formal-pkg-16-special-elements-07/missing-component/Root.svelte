<script>
	import Lost from './Lost.svelte';
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

{#if v('more')}<Lost {v} />{/if}<Inner {v} /><svelte:head><meta name="root" content={v('a')} /></svelte:head>
