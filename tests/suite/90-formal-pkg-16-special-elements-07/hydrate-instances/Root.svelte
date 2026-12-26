<script>
	import Item from './Item.svelte';
	import Extra from './Extra.svelte';
	let { v } = $props();
</script>

{#each v('l') as k (k)}<Item {v} />{/each}{#if v('c')}<Extra {v} />{/if}<svelte:head><meta name="root" content={v('a')} /></svelte:head>
