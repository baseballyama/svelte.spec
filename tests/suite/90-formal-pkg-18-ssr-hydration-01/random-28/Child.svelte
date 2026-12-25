<script>
	let { v = 'fallback', w } = $props();
</script>

<b>{v}/{w}</b><svelte:head><meta name={v}></svelte:head>
