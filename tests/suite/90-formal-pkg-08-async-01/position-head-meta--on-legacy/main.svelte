<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:head>
	<meta name="x" content={await get("c")} />
</svelte:head>
