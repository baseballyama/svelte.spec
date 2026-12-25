<script>
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<svelte:head>
	<title>{await get("t")}</title>
</svelte:head>
