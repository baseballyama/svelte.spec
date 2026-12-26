<script>
	let { v } = $props();
</script>

<svelte:head>{#if v('c')}<meta name="yes" content={v('a')} />{:else}<meta name="no" content={v('a')} />{/if}{#each v('l') as k (k)}<meta name="item" content={k} /><link rel={v('a')} />{/each}{#key v('k')}<meta name="key" content={v('a')} />{/key}<meta name="end" content={v('a')} /></svelte:head>
