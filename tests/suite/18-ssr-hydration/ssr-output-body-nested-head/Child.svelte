<script>
	let { n } = $props();
</script>

<svelte:head>
	<meta name="item" content={n} />
</svelte:head>

<li>{n}</li>
