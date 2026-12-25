<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:head>
	<title>a {await get("t")} b</title>
</svelte:head>
