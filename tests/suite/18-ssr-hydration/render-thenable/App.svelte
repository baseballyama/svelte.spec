<script>
	let { name } = $props();
</script>

<svelte:head>
	<meta name="description" content={name} />
</svelte:head>

<h1>Hello {name}</h1>
