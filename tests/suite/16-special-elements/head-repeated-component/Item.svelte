<script>
	let { i, n } = $props();
</script>

<svelte:head><meta name={'spec-item-' + i} content={String(n)} /></svelte:head>
<p>{i}</p>
