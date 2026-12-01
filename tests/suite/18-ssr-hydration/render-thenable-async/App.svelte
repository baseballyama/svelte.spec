<script>
	const name = await Promise.resolve('world');
</script>

<svelte:head>
	<meta name="description" content={name} />
</svelte:head>

<h1>Hello {name}</h1>
