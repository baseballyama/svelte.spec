<script>
	let { v } = $props();
</script>

<svelte:body onmouseenter={v('b1')} use:act={v('b2')} {@attach v('b3')} />{v('c')}<svelte:head><meta name="m" content={v('d')} /></svelte:head>
