<script>
	let { v } = $props();
</script>

<svelte:window onresize={v('w1')} bind:scrollY={() => v('w2'), () => v('w2 set')} bind:online={() => v('w3'), () => v('w3 set')} use:act={v('w4')} {@attach v('w5')} />{v('c')}<svelte:head><meta name="m" content={v('d')} /></svelte:head>
