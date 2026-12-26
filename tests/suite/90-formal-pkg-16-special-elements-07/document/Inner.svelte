<script>
	let { v } = $props();
</script>

<svelte:document onvisibilitychange={v('d1')} bind:activeElement={() => v('d2'), () => v('d2 set')} use:act={v('d3')} {@attach v('d4')} />{v('c')}<svelte:head><meta name="m" content={v('d')} /></svelte:head>
