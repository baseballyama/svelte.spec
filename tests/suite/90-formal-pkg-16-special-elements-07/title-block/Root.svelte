<script>
	let { v } = $props();
</script>

<svelte:head>{#if v('c')}<title>hidden {v('a')}</title>{:else}<meta name="else" content={v('a')} />{/if}{#each v('l') as k (k)}<title>item {k}{v('a')}</title>{/each}</svelte:head>
